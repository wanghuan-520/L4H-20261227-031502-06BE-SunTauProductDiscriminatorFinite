import TauSparseInput
import TauData

open Polynomial SunPacked SunTauCertificate

namespace SunTauData

def cutoff : ℕ := 13585
def base : ℤ := 2 ^ (192 : ℕ)
def limit : ℤ := 235 ^ (24 : ℕ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounded_data : coefficients.all (fun a => decide (|a| ≤ limit)) = true := by
  decide +kernel

lemma bound_at (i : ℕ) : |coefficients[i]?.getD 0| ≤ limit := by
  by_cases h : i < coefficients.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp bounded_data _ (List.getElem_mem h))
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none]
    norm_num [limit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packed_data :
    ((packedPentagonal 117 base % (base ^ cutoff)) ^ 24) % (base ^ cutoff) =
      packBlocks base blocks % (base ^ cutoff) := by
  decide +kernel

theorem coefficient_agrees (i : ℕ) (hi : i < cutoff) :
    coefficients[i]?.getD 0 = sunTau (i + 1) := by
  have identity :
      (sparsePentagonal 117 ^ 24).eval base ≡
        (ofCoeffs coefficients).eval base [ZMOD base ^ cutoff] := by
    rw [eval_pow, eval_sparsePentagonal, eval_ofCoeffs, coefficients, ← packBlocks_eq]
    exact (modEq_reduce _ _).trans packed_data
  have bound_sum : 2 * limit < base := by norm_num [base, limit]
  have equalCoeff := coeff_eq_of_eval_modEq (by norm_num [base] : 0 < base) cutoff
    (sparsePentagonal 117 ^ 24) (ofCoeffs coefficients) (by
      intro j _
      rw [coeff_ofCoeffs]
      have hp : |(sparsePentagonal 117 ^ 24).coeff j| ≤ limit := by
        simpa [limit] using coeff_sparsePentagonal_pow_bound 117 24 j
      have hq := bound_at j
      obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
      obtain ⟨hq₁, hq₂⟩ := abs_le.mp hq
      omega) identity i hi
  rw [coeff_ofCoeffs] at equalCoeff
  rw [sunTau_eq_sparsePentagonal (B := 117) (by unfold cutoff at hi; omega),
    show i + 1 = i.succ by rfl, coeff_X_mul]
  simpa using equalCoeff.symm

end SunTauData

#print axioms SunTauData.coefficient_agrees
