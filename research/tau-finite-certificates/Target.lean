import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Nat

noncomputable def sunTau (k : ℕ) : ℤ :=
  (Polynomial.X * ∏ d ∈ Finset.Icc 1 k,
    ((1 : Polynomial ℤ) - Polynomial.X ^ d) ^ 24).coeff k

noncomputable def sunTauProduct (k : ℕ) : ℤ :=
  sunTau k * (sunTau k - 1)

def sunSeparates (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
    ¬ sunTauProduct i ≡ sunTauProduct j [ZMOD (m : ℤ)]

def sunMinModulus (n m : ℕ) : Prop :=
  IsLeast {d : ℕ | sunSeparates n d} m

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 13585 →
    ∃ m : ℕ, sunMinModulus n m ∧
      (n = 1 → m = 1) ∧ (n = 37 → m = 5 ^ 4) ∧
      (n ≠ 1 → n ≠ 37 → m.Prime)
