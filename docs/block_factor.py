"""First-drop search with translated factorial blocks. Standard-library Python.

Coefficient lists run from constant to leading term. All coefficients live in
Z/nZ, including when n is composite, and the empty list represents zero.
"""

from math import gcd, isqrt


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def poly_mul(left, right, n):
    if not left or not right:
        return []
    slots = len(left) + len(right) - 1
    if min(len(left), len(right)) <= 4:
        coeffs = [0] * slots
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                coeffs[i + j] += a * b
        return trim([c % n for c in coeffs])

    # Every integer-convolution coefficient is below the base. Packing permits
    # the host's fast big-integer multiply with no cross-coefficient carries.
    bound = min(len(left), len(right)) * (n - 1) ** 2
    width = (bound.bit_length() + 7) // 8

    def pack(values):
        return int.from_bytes(b"".join(v.to_bytes(width, "little") for v in values), "little")

    product = (pack(left) * pack(right)).to_bytes(slots * width, "little")
    return trim([int.from_bytes(product[i : i + width], "little") % n
                 for i in range(0, len(product), width)])


def product_levels(factors, n):
    """Balanced product tree, with the original factors at level zero."""
    levels = [factors]
    while len(levels[-1]) > 1:
        row = levels[-1]
        next_row = [poly_mul(row[i], row[i + 1], n) for i in range(0, len(row) - 1, 2)]
        if len(row) % 2:
            next_row.append(row[-1])
        levels.append(next_row)
    return levels


def inverse_series(unit, length, n):
    """Inverse modulo X^length. The reversed monic divisor has constant 1."""
    assert unit[0] == 1
    inv = [1]
    precision = 1
    while precision < length:
        precision = min(2 * precision, length)
        residue = poly_mul(unit[:precision], inv, n)[:precision]
        correction = [(-a) % n for a in residue]
        correction[0] = (2 - residue[0]) % n
        inv = poly_mul(inv, correction, n)[:precision]
    return inv


def remainder(poly, monic, n):
    """Remainder over Z/nZ. Reversal/Newton division needs no field inverses."""
    assert monic[-1] == 1
    if len(poly) < len(monic):
        return poly
    degree = len(monic) - 1
    q_length = len(poly) - degree
    if min(q_length, degree) <= 8:
        work = poly.copy()
        for i in range(len(poly) - 1, degree - 1, -1):
            top = work[i]
            for j, value in enumerate(monic[:-1]):
                work[i - degree + j] = (work[i - degree + j] - top * value) % n
        return trim(work[:degree])

    inv = inverse_series(monic[::-1], q_length, n)
    qrev = poly_mul(poly[-q_length:][::-1], inv, n)[:q_length]
    qrev += [0] * (q_length - len(qrev))
    # Only coefficients below the divisor's degree contribute to the remainder.
    prod = poly_mul(qrev[::-1][:degree], monic[:degree], n)
    return trim([(poly[i] - (prod[i] if i < len(prod) else 0)) % n for i in range(degree)])


def multipoint(poly, points, n):
    if not points:
        return []
    levels = product_levels([[(-p) % n, 1] for p in points], n)
    residues = [remainder(poly, levels[-1][0], n)]
    for children in reversed(levels[:-1]):
        residues = [remainder(residues[i // 2], child, n) for i, child in enumerate(children)]
    return [r[0] if r else 0 for r in residues]


def block_products(n, width=None):
    """Partition [1, floor(sqrt(n))] into full translated blocks and a clipped tail."""
    if n < 2:
        raise ValueError("n must be at least 2")
    limit = isqrt(n)
    if width is None:
        width = isqrt(limit - 1) + 1
    if not 1 <= width <= limit:
        raise ValueError("width must be in [1, floor(sqrt(n))]")
    full, tail = divmod(limit, width)
    poly = product_levels([[i % n, 1] for i in range(1, width + 1)], n)[-1][0]
    values = multipoint(poly, range(0, full * width, width), n)
    if tail:
        v = 1
        for k in range(full * width + 1, limit + 1):
            v = v * k % n
        values.append(v)
    return width, values


def first_label(n):
    width, values = block_products(n)
    limit = isqrt(n)
    for j, value in enumerate(values):
        if gcd(n, value) == 1:
            continue
        start = j * width + 1
        for k in range(start, min(start + width, limit + 1)):
            if gcd(n, k) > 1:
                return k
        raise AssertionError("noncoprime block without a noncoprime member")
    return n


def trial_label(n):
    if n < 2:
        raise ValueError("n must be at least 2")
    if n % 2 == 0:
        return 2
    for k in range(3, isqrt(n) + 1, 2):
        if n % k == 0:
            return k
    return n


def walk(n, label):
    if n < 1:
        raise ValueError("n must be positive")
    shells = [n]
    while n > 1:
        n //= label(n)
        shells.append(n)
    return shells
