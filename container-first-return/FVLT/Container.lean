import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Factorization.Basic

/-! Robin Miller's container. N is the unreduced number of positions.
The subgroup of integer multiples of a describes a cycle through zero. -/
namespace FVLT.Container

noncomputable def period (N a : ℕ) := addOrderOf (a : ZMod N)
noncomputable def cycles (N a : ℕ) := Nat.card (ZMod N ⧸ AddSubgroup.zmultiples (a : ZMod N))

variable {N : ℕ} (h : 0 < N) (a : ℕ)
include h

theorem period_pos : 0 < period N a := by
  let : NeZero N := ⟨h.ne'⟩
  exact addOrderOf_pos _

theorem period_formula : period N a = N / N.gcd a :=
  ZMod.addOrderOf_coe a h.ne'

omit h in
theorem returns (t : ℕ) : N ∣ t * a ↔ period N a ∣ t := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, period,
    addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]

theorem first_return (x : ZMod N) :
    IsLeast {t : ℕ | 0 < t ∧ x + t • (a : ZMod N) = x} (period N a) := by
  simp only [add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact ⟨⟨period_pos h a, dvd_refl _⟩, fun _ ht => Nat.le_of_dvd ht.1 ht.2⟩

theorem partition_size : N = cycles N a * period N a := by
  classical
  let : NeZero N := ⟨h.ne'⟩
  have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (AddSubgroup.zmultiples (a : ZMod N))
  rw [Nat.card_eq_fintype_card, ZMod.card,
     @Nat.card_eq_fintype_card (↥(AddSubgroup.zmultiples (a : ZMod N))),
    Fintype.card_zmultiples] at e
  exact e

theorem cycles_formula : cycles N a = N.gcd a := by
  apply Nat.mul_right_cancel (period_pos h a)
  rw [← partition_size h a, period_formula h a, Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)]

theorem recover : N / period N a = N.gcd a :=
  (Nat.div_eq_of_eq_mul_left (period_pos h a) (partition_size h a)).trans (cycles_formula h a)

theorem observed_factor {T : ℕ} (obs : IsLeast {t : ℕ | 0 < t ∧ N ∣ t * a} T) :
    N / T = N.gcd a ∧ N = (N / T) * T := by
  have e : T = period N a := obs.unique (by
    simp only [returns]
    exact ⟨⟨period_pos h a, dvd_refl _⟩, fun _ ht => Nat.le_of_dvd ht.1 ht.2⟩)
  rw [e, recover h a, ← cycles_formula h a]
  exact ⟨rfl, partition_size h a⟩

theorem proper_split (lo : 1 < period N a) (hi : period N a < N) :
    1 < N / period N a ∧ N / period N a < N ∧ N = N / period N a * period N a := by
  rw [recover h a, ← cycles_formula h a]
  have e := partition_size h a
  have c : 1 < cycles N a := by
    by_contra! hc
    have := Nat.mul_le_mul_right (period N a) hc
    rw [one_mul] at this
    omega
  exact ⟨c, lt_of_lt_of_eq (by simpa using Nat.mul_lt_mul_of_pos_left lo (show 0 < cycles N a by omega)) e.symm, e⟩

theorem prime_exponents :
    N.factorization = (N / period N a).factorization + (period N a).factorization := by
  rw [recover h a]
  have e : N.gcd a * period N a = N := by
    rw [period_formula h a, Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)]
  exact (congrArg Nat.factorization e.symm).trans
    (Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ h).ne' (period_pos h a).ne')

theorem scale (c : ℕ) (hc : 0 < c) :
    period (c*N) (c*a) = period N a ∧ cycles (c*N) (c*a) = c * cycles N a := by
  rw [period_formula (Nat.mul_pos hc h), period_formula h, cycles_formula (Nat.mul_pos hc h),
    cycles_formula h, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hc]
  exact ⟨rfl, rfl⟩

theorem divisor_test (d : ℕ) : N / period N d = d ↔ d ∣ N := by
  rw [recover h d]
  exact ⟨fun e => e ▸ Nat.gcd_dvd_left N d, fun hd => Nat.gcd_eq_right hd⟩

end FVLT.Container
