import FVLT.Container
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp

namespace FVLT.Container
open Complex

/-- Direction after t steps of a positions each, in full turns. -/
noncomputable def phase (N a t : ℕ) : ℂ :=
  exp ((t * (a : ℂ) / N) * (2 * Real.pi * I))

/-- Original π-based phase, with k fixed and t the integer step index. -/
noncomputable def spin (N k t : ℕ) : ℂ :=
  exp (I * Real.pi * k * t / N)

variable {N : ℕ} (h : 0 < N) (a : ℕ)
include h

theorem phase_return (t : ℕ) : phase N a t = 1 ↔ period N a ∣ t := by
  have n : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have w : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [phase, exp_eq_one_iff, ← returns, ← Int.natCast_dvd_natCast]
  push_cast
  constructor
  · rintro ⟨m, hm⟩
    have e := (div_eq_iff n).mp (mul_right_cancel₀ w hm)
    refine ⟨m, ?_⟩
    rw [mul_comm (N : ℤ)]
    exact_mod_cast e
  · rintro ⟨m, hm⟩
    refine ⟨m, congrArg (fun x : ℂ => x * (2 * Real.pi * I)) ((div_eq_iff n).mpr ?_)⟩
    rw [mul_comm (m : ℂ)]
    exact_mod_cast hm

omit h in
theorem phase_orbit (t : ℕ) : phase N a t = phase N a 1 ^ t := by
  rw [phase, phase, ← exp_nat_mul]
  congr 1
  ring

theorem phase_first : IsLeast {t : ℕ | 0 < t ∧ phase N a t = 1} (period N a) := by
  simp only [phase_return h]
  exact ⟨⟨period_pos h a, dvd_refl _⟩, fun _ ht => Nat.le_of_dvd ht.1 ht.2⟩

theorem scale_phase (c : ℕ) (hc : 0 < c) :
    phase (c*N) (c*a) = phase N a := by
  funext t
  unfold phase
  push_cast
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  congr 1
  field_simp

theorem spin_return (t : ℕ) : spin N a t = 1 ↔ period (2*N) a ∣ t := by
  rw [← phase_return (by omega : 0 < 2*N) a t, spin, phase]
  push_cast
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

omit h in
theorem even_spin : spin N (2*a) = phase N a := by
  funext t
  unfold spin phase
  push_cast
  congr 1
  ring

theorem spin_recovery {T : ℕ} (obs : IsLeast {t : ℕ | 0 < t ∧ spin N (2*a) t = 1} T) :
    N / T = N.gcd a ∧ N = (N / T) * T := by
  rw [even_spin] at obs
  apply observed_factor h a
  simpa only [returns, phase_return h] using obs


/-- Works for every k, including odd half-tooth steps.
The inferred gcd with 2N can be restricted back to the original container N. -/
theorem spin_any {T : ℕ} (obs : IsLeast {t : ℕ | 0 < t ∧ spin N a t = 1} T) :
    (2*N) / T = (2*N).gcd a ∧ N.gcd ((2*N) / T) = N.gcd a := by
  have e : (2*N) / T = (2*N).gcd a := by
    apply (observed_factor (show 0 < 2*N by omega) a (T := T) ?_).1
    simpa only [returns, spin_return h] using obs
  rw [e, ← Nat.gcd_assoc, Nat.gcd_eq_left (dvd_mul_left N 2)]
  exact ⟨rfl, rfl⟩

/-- Fixed nonzero radial scaling leaves the observed first return unchanged. -/
theorem point_first (R : ℂ) (hr : R ≠ 0) :
    IsLeast {t : ℕ | 0 < t ∧ R * spin N (2*a) t = R} (period N a) := by
  rw [even_spin]
  simpa only [mul_eq_left₀ hr] using phase_first h a

omit h in
theorem vernier :
    phase 35 5 = phase 7 1 ∧ period 35 5 = 7 ∧ cycles 35 5 = 5 ∧ cycles 7 1 = 1 := by
  refine ⟨scale_phase (N := 7) (by decide) 1 5 (by decide), ?_⟩
  rw [period_formula (by decide : 0 < 35), cycles_formula (by decide : 0 < 35),
    cycles_formula (by decide : 0 < 7)]
  decide

omit h in
theorem impossible_decoder :
    ¬ ∃ f : (ℕ → ℂ) → ℕ, ∀ n b : ℕ, 0 < n → f (phase n b) = n.gcd b := by
  rintro ⟨f, hf⟩
  have e := congrArg f vernier.1
  rw [hf 35 5 (by decide), hf 7 1 (by decide)] at e
  exact (by decide : Nat.gcd 35 5 ≠ Nat.gcd 7 1) e

omit h in
theorem boundary_cases :
    period 1 0 = 1 ∧ period 35 0 = 1 ∧ period 25 9 = 25 ∧
    period 70 5 = 14 ∧ period 12 6 = 2 ∧ period 12 18 = 2 := by
  simp only [period_formula (by decide : 0 < 1), period_formula (by decide : 0 < 35),
    period_formula (by decide : 0 < 25), period_formula (by decide : 0 < 70),
    period_formula (by decide : 0 < 12)]
  decide

end FVLT.Container
