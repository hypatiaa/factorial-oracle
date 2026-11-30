"""Run with python replay.py > replay.json alongside block_factor.py."""

import json
import math
import platform
import statistics
import time
from fractions import Fraction

import numpy as np
import pennylane as qml

from block_factor import first_label, trial_label


def time_first_label():
    p, q = 100_000_007, 130_000_001
    n = p * q
    assert trial_label(p) == p and trial_label(q) == q
    methods = [("odd_trial", trial_label), ("shifted_blocks", first_label)]
    for _, fn in methods:
        assert fn(10_007**2) == 10_007
    rounds = []
    for i in range(3):
        row = []
        for name, fn in (methods if i % 2 == 0 else reversed(methods)):
            start = time.perf_counter_ns()
            label = fn(n)
            ms = (time.perf_counter_ns() - start) / 1e6
            assert label == p
            row.append(dict(method=name, ms=ms, label=label))
        rounds.append(row)
    medians = {name: statistics.median(entry["ms"] for row in rounds for entry in row
                                       if entry["method"] == name) for name, _ in methods}
    return dict(n=str(n), p=p, q=q, rounds=rounds, median_ms=medians,
                trial_over_blocks=medians["odd_trial"] / medians["shifted_blocks"])


def measure(name, step, initial, expected):
    # Four work wires represent 0..15. Fix the unused basis state 15.
    perm = [step(x) for x in range(15)] + [15]
    assert sorted(perm) == list(range(16))
    matrix = np.eye(16)[:, perm].T
    phase = list(range(8))
    work = list(range(8, 12))
    device = qml.device("default.qubit", wires=12)

    @qml.qnode(device)
    def circuit():
        if initial == 1:
            qml.PauliX(wires=work[-1])
        qml.QuantumPhaseEstimation(matrix, target_wires=work, estimation_wires=phase)
        return qml.probs(wires=phase)

    probs = np.asarray(circuit())
    assert abs(float(probs.sum()) - 1) < 1e-10
    # Find the first exact return, independently of the phase register.
    x = initial
    for period in range(1, 16):
        x = step(x)
        if x == initial:
            break
    assert x == initial and period == expected
    # Score every bin, with no peak selection and no multiples/LCM rescue.
    bins = [j for j in range(256) if Fraction(j, 256).limit_denominator(15).denominator == period]
    peak = max(bins, key=lambda j: probs[j])
    # Independent spectrum for a basis state on a cycle: a uniform mixture
    # of eigenphases h/period, each with its finite-register Fourier response.
    delta = np.arange(period)[:, None] / period - np.arange(256)[None, :] / 256
    amplitudes = np.exp(2j * np.pi * np.arange(256)[:, None, None] * delta).mean(axis=0)
    error = float(np.max(np.abs(probs - (abs(amplitudes)**2).mean(axis=0))))
    assert error < 1e-10
    return dict(name=name, start=initial, period=period, best_accepted_bin=peak,
                accepted_probability=float(probs[bins].sum()), max_spectrum_error=error,
                probabilities=probs.tolist())


def main():
    timings = time_first_label()
    spectra = []
    for k in range(1, math.isqrt(15) + 1):
        stride = math.factorial(k) % 15
        spectra.append(measure(f"add {k}!", lambda x: (x + stride) % 15, 0,
                               15 // math.gcd(15, stride)))
    spectra.append(measure("multiply by 2", lambda x: 2 * x % 15, 1, 4))
    drop = next(k for k, row in enumerate(spectra[:-1], 1) if row["period"] < 15)
    assert drop == first_label(15) == 15 // spectra[drop-1]["period"] == 3
    half_power = pow(2, spectra[-1]["period"] // 2, 15)
    assert [math.gcd(half_power + sign, 15) for sign in (-1, 1)] == [3, 5]
    print(json.dumps(dict(python=platform.python_version(), system=platform.system(),
                          arch=platform.machine(), pennylane=qml.__version__, numpy=np.__version__,
                          device="default.qubit", shots=None, timings=timings, spectra=spectra),
                     indent=2))


if __name__ == "__main__":
    main()
