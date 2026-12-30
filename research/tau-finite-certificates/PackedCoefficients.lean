import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace SunPacked

open Polynomial

private theorem eq_of_close_modEq {a b B : ℤ}
    (low : -B < b - a) (high : b - a < B) (h : a ≡ b [ZMOD B]) :
    a = b := by
  obtain ⟨q, hq⟩ := h.dvd
  have hB : 0 < B := by omega
  rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
  · have hq₁ : q ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hq₁ hB.le
    simp only [mul_neg, mul_one] at hmul
    omega
  · simp at hq
    omega
  · have hq₁ : 1 ≤ q := by omega
    have hmul := mul_le_mul_of_nonneg_left hq₁ hB.le
    simp only [mul_one] at hmul
    omega

private theorem eval_split (p : ℤ[X]) (B : ℤ) :
    p.eval B = B * p.divX.eval B + p.coeff 0 := by
  have h := congrArg (fun q : ℤ[X] => q.eval B) (X_mul_divX_add p)
  simpa using h.symm

/-- Packed evaluations modulo a radix power uniquely determine coefficients in
a common interval narrower than the radix. No nonnegative-coefficient
hypothesis is needed. -/
theorem coeff_eq_of_eval_modEq {B : ℤ} (hB : 0 < B) (n : ℕ) (p q : ℤ[X])
    (bounded : ∀ i < n, -B < q.coeff i - p.coeff i ∧ q.coeff i - p.coeff i < B)
    (packed : p.eval B ≡ q.eval B [ZMOD B ^ n]) :
    ∀ i < n, p.coeff i = q.coeff i := by
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    have tail := packed
    rw [pow_succ', eval_split p, eval_split q] at tail
    have first : p.coeff 0 = q.coeff 0 := by
      obtain ⟨hl, hh⟩ := bounded 0 (Nat.zero_lt_succ n)
      refine eq_of_close_modEq hl hh ?_
      simpa only [Int.modulus_mul_add_modEq_iff, Int.modEq_modulus_mul_add_iff] using
        Int.ModEq.of_mul_right (B ^ n) tail
    rw [first] at tail
    have reduced := Int.ModEq.mul_left_cancel' hB.ne'
      (Int.ModEq.add_right_cancel' (q.coeff 0) tail)
    have ht : ∀ i < n, p.divX.coeff i = q.divX.coeff i := by
      apply ih _ _ ?_ reduced
      intro i hi
      simpa only [coeff_divX] using bounded (i + 1) (by omega)
    intro i hi
    cases i with
    | zero => exact first
    | succ i => simpa only [coeff_divX] using ht i (by omega)

/-- Interpret coefficients in increasing degree order. -/
noncomputable def ofCoeffs : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => C a + X * ofCoeffs as

def pack (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + B * pack B as

@[simp] theorem eval_ofCoeffs (B : ℤ) (as : List ℤ) :
    (ofCoeffs as).eval B = pack B as := by
  induction as with
  | nil => simp [ofCoeffs, pack]
  | cons a as ih => simp [ofCoeffs, pack, ih]

theorem coeff_ofCoeffs (as : List ℤ) (i : ℕ) :
    (ofCoeffs as).coeff i = as[i]?.getD 0 := by
  induction as generalizing i with
  | nil => simp [ofCoeffs]
  | cons a as ih =>
    cases i with
    | zero => simp [ofCoeffs]
    | succ i => simpa only [ofCoeffs, coeff_add, coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_add,
        coeff_X_mul, List.getElem?_cons_succ] using ih i

theorem pack_append (B : ℤ) (as bs : List ℤ) :
    pack B (as ++ bs) = pack B as + B ^ as.length * pack B bs := by
  induction as with
  | nil => simp [pack]
  | cons a as ih =>
    simp only [List.cons_append, pack, List.length_cons, ih, pow_succ]
    ring

/-- Evaluate blocks in increasing degree order. Keeping the blocks small
avoids growing the packed integer once per coefficient. -/
def packBlocks (B : ℤ) : List (List ℤ) → ℤ
  | [] => 0
  | as :: rest => pack B as + B ^ as.length * packBlocks B rest

theorem packBlocks_eq (B : ℤ) (blocks : List (List ℤ)) :
    packBlocks B blocks = pack B blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons as rest ih => simp [packBlocks, List.flatten_cons, pack_append, ih]

theorem modEq_reduce {M : ℤ} (a : ℤ) (n : ℕ) :
    a ^ n ≡ (a % M) ^ n [ZMOD M] := by
  exact Int.ModEq.pow n (by simp [Int.ModEq])

end SunPacked

#print axioms SunPacked.coeff_eq_of_eval_modEq
#print axioms SunPacked.coeff_ofCoeffs
