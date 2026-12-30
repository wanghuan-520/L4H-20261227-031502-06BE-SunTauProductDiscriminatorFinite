import TauPentagonalBridge
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Int.ModEq

open Polynomial

namespace SunTauCertificate

/-- The finite sparse part of the Euler pentagonal series. Each summand
corresponds to one integer between `-B` and `B`. -/
noncomputable def sparsePentagonal (B : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (2 * B + 1),
    monomial (pentagonal ((j : ℤ) - B)) (((j : ℤ) - B).negOnePow : ℤ)

/-- Integer encoding of the sparse polynomial at base `b`. -/
def packedPentagonal (B : ℕ) (b : ℤ) : ℤ :=
  ((List.range (2 * B + 1)).map fun (j : ℕ) =>
    ((((j : ℤ) - B).negOnePow : ℤ) * b ^ pentagonal ((j : ℤ) - B))).sum

theorem eval_sparsePentagonal (B : ℕ) (b : ℤ) :
    (sparsePentagonal B).eval b = packedPentagonal B b := by
  rw [sparsePentagonal, packedPentagonal, eval_finsetSum]
  simp only [eval_monomial]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem eval_X_sparsePentagonal_pow (B : ℕ) (b : ℤ) :
    (X * sparsePentagonal B ^ 24).eval b = b * (packedPentagonal B b) ^ 24 := by
  simp [eval_sparsePentagonal]

/-- Radix encoding omitting the terms whose degrees vanish modulo `b^N`. -/
def packedPentagonalPrefix (B N : ℕ) (b : ℤ) : ℤ :=
  ((List.range (2 * B + 1)).map fun (j : ℕ) =>
    let k : ℤ := (j : ℤ) - B
    if pentagonal k < N then (k.negOnePow : ℤ) * b ^ pentagonal k else 0).sum

theorem packedPentagonal_modEq_prefix (B N : ℕ) (b : ℤ) :
    packedPentagonal B b ≡ packedPentagonalPrefix B N b [ZMOD b ^ N] := by
  unfold packedPentagonal packedPentagonalPrefix
  generalize List.range (2 * B + 1) = indices
  induction indices with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Int.ModEq.add ?_ ih
    split
    · exact Int.ModEq.refl _
    · apply Int.modEq_zero_iff_dvd.mpr
      exact (pow_dvd_pow _ (by omega)).mul_left _

theorem eval_X_sparsePentagonal_pow_modEq_prefix (B N : ℕ) (b : ℤ) :
    (X * sparsePentagonal B ^ 24).eval b ≡
      b * (packedPentagonalPrefix B N b) ^ 24 [ZMOD b ^ N] := by
  rw [eval_X_sparsePentagonal_pow]
  exact ((packedPentagonal_modEq_prefix B N b).pow 24).mul_left b

private theorem pentagonal_outside {k : ℤ} {B : ℕ}
    (hk : k < -(B : ℤ) ∨ (B : ℤ) < k) : B ^ 2 < pentagonal k := by
  have hBB : 0 ≤ (B : ℤ) := by positivity
  have hsq : (B : ℤ) ^ 2 < k ^ 2 := by
    rcases hk with h | h
    · nlinarith only [mul_pos (show 0 < -k - B by omega)
        (show 0 < -k + B by omega)]
    · nlinarith only [mul_pos (show 0 < k - B by omega)
        (show 0 < k + B by omega)]
  have hkk : k ≤ k ^ 2 := by
    by_cases h : 0 ≤ k
    · by_cases hz : k = 0
      · simp [hz]
      · nlinarith only [mul_nonneg h (show 0 ≤ k - 1 by omega)]
    · nlinarith [sq_nonneg k]
  have he := two_mul_natCast_pentagonal k
  exact_mod_cast (show (B : ℤ) ^ 2 < (pentagonal k : ℤ) by nlinarith)

theorem coeff_sparsePentagonal {B d : ℕ} (hd : d ≤ B ^ 2) :
    (sparsePentagonal B).coeff d = PowerSeries.coeff d (PowerSeries.pentagonalSeries ℤ) := by
  classical
  unfold sparsePentagonal
  simp only [finsetSum_coeff, coeff_monomial]
  by_cases hm : d ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    have hk : -(B : ℤ) ≤ k ∧ k ≤ (B : ℤ) := by
      constructor <;> by_contra! h
      · exact (not_lt_of_ge hd) (pentagonal_outside (Or.inl h))
      · exact (not_lt_of_ge hd) (pentagonal_outside (Or.inr h))
    let j := (k + B).toNat
    have hj : (j : ℤ) - B = k := by
      dsimp [j]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ k + B)]
      omega
    have hjB : j ∈ Finset.range (2 * B + 1) := by
      apply Finset.mem_range.mpr
      omega
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rw [Finset.sum_eq_single_of_mem j hjB]
    · rw [hj, ite_eq_left rfl]
      rfl
    · intro i _ hij
      have hp : pentagonal ((i : ℤ) - B) ≠ pentagonal k := by
        rw [ne_eq, pentagonal_inj]
        omega
      simp [hp]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : pentagonal ((j : ℤ) - B) ≠ d := fun he => hm ⟨_, he⟩
    simp [h]

/-- A cutoff `B` suffices through degree `B²`. The bound includes the
coefficient of the frozen expression even at the boundary. -/
theorem sunTau_eq_sparsePentagonal {B k : ℕ} (hk : k ≤ B ^ 2 + 1) :
    sunTau k = (X * sparsePentagonal B ^ 24).coeff k := by
  have hd : (PowerSeries.X : PowerSeries ℤ) ^ (B ^ 2 + 1) ∣
      ((sparsePentagonal B : Polynomial ℤ) : PowerSeries ℤ) -
        PowerSeries.pentagonalSeries ℤ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, coeff_sparsePentagonal (by omega), sub_self]
  have hd2 : (PowerSeries.X : PowerSeries ℤ) ^ (B ^ 2 + 1 + 1) ∣
      PowerSeries.X * ((sparsePentagonal B : Polynomial ℤ) : PowerSeries ℤ) ^ 24 -
        PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 24 := by
    rw [pow_succ', ← mul_sub]
    exact mul_dvd_mul_left _ (hd.trans (sub_dvd_pow_sub_pow _ _ 24))
  have he := PowerSeries.X_pow_dvd_iff.mp hd2 k (by omega)
  rw [map_sub, sub_eq_zero] at he
  rw [sunTau_eq_pentagonal_coeff, ← he, ← Polynomial.coeff_coe]
  simp

/-- The absolute value of a coefficient of the shifted sparse power is bounded
by the number of ordered choices of one signed term per factor. -/
theorem coeff_sparsePentagonal_pow_bound (B e k : ℕ) :
    |(sparsePentagonal B ^ e).coeff k| ≤ ((2 : ℤ) * B + 1) ^ e := by
  induction e generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split <;> norm_num
  | succ e ih =>
    rw [pow_succ', sparsePentagonal, Finset.sum_mul, finsetSum_coeff]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range (2 * B + 1), ((2 : ℤ) * B + 1) ^ e := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        split
        · rw [abs_mul, Int.abs_negOnePow, one_mul]
          exact ih _
        · rw [mul_zero, abs_zero]
          positivity
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, pow_succ']
        push_cast
        rfl

theorem coeff_X_sparsePentagonal_pow_bound (B k : ℕ) :
    |(X * sparsePentagonal B ^ 24).coeff k| ≤ ((2 : ℤ) * B + 1) ^ 24 := by
  cases k with
  | zero => rw [coeff_X_mul_zero, abs_zero]; positivity
  | succ k => rw [coeff_X_mul]; exact coeff_sparsePentagonal_pow_bound _ _ _

theorem sunTau_bound {B k : ℕ} (hk : k ≤ B ^ 2 + 1) :
    |sunTau k| ≤ ((2 : ℤ) * B + 1) ^ 24 := by
  rw [sunTau_eq_sparsePentagonal hk]
  exact coeff_X_sparsePentagonal_pow_bound _ _

#print axioms coeff_sparsePentagonal_pow_bound
#print axioms coeff_X_sparsePentagonal_pow_bound
#print axioms sunTau_bound

#print axioms eval_X_sparsePentagonal_pow_modEq_prefix
#print axioms eval_sparsePentagonal
#print axioms sunTau_eq_sparsePentagonal

end SunTauCertificate
