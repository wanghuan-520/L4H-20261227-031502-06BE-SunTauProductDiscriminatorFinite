import Bounds
import Mathlib.Data.Nat.Prime.Basic

namespace SunCollisionChecks

def checkAt (read : ℕ → ℤ) (n m code : ℕ) : Bool :=
  let i := code % 16384
  let j := code / 16384
  decide (i < j ∧ j < n) &&
    decide (read i % (m : ℤ) = read j % (m : ℤ))

def checkBlock (read : ℕ → ℤ) (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, code :: rest => checkAt read n m code && checkBlock read n (m+1) rest

theorem block_of_check {read : ℕ → ℤ} {n start : ℕ} (codes : List ℕ)
    (sound : ∀ i < n, read i = sunTauProduct (i+1))
    (ok : checkBlock read n start codes = true) :
    ∀ m, start ≤ m → m < start + codes.length → SunBounds.Collision n m := by
  induction codes generalizing start with
  | nil =>
    intro m hlo hhi
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons code rest ih =>
    intro m hlo hhi
    simp only [checkBlock,Bool.and_eq_true] at ok
    by_cases h : m = start
    · subst m
      have hc := ok.1
      simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨hij,hjn⟩, he⟩ := hc
      have hin := hij.trans hjn
      rw [sound _ hin, sound _ hjn] at he
      exact ⟨_, _, by omega, by omega, by omega, he⟩
    · exact ih ok.2 m (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hhi)

/-- Check a supplied packed pair of zero-based indices. -/
def pairCheck (values : Array ℤ) (n m code : ℕ) : Bool :=
  let i := code % 16384
  let j := code / 16384
  decide (i < j ∧ j < n) &&
    decide (values[i]?.getD 0 % (m : ℤ) = values[j]?.getD 0 % (m : ℤ))

theorem collision_of_pair (values : Array ℤ) {n m code : ℕ}
    (hlen : n ≤ values.size)
    (read : ∀ i (hi : i < n), values[i]'(hi.trans_le hlen) = sunTauProduct (i+1))
    (ok : pairCheck values n m code = true) : SunBounds.Collision n m := by
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hij,hjn⟩, hmod⟩ := ok
  let i := code % 16384
  let j := code / 16384
  have hin : i < n := hij.trans hjn
  change i < j at hij
  change j < n at hjn
  change values[i]?.getD 0 % (m : ℤ) = values[j]?.getD 0 % (m : ℤ) at hmod
  rw [Array.getElem?_eq_getElem (hin.trans_le hlen),
    Array.getElem?_eq_getElem (hjn.trans_le hlen), Option.getD_some, Option.getD_some,
    read i hin, read j hjn] at hmod
  exact ⟨i+1,j+1, by omega, by omega, by omega, hmod⟩

/-- A verified pair can also exclude a divisor at an earlier prefix, if its
second index is already within that prefix. -/
theorem collision_of_pair_dvd (values : Array ℤ) {n m d code : ℕ}
    (hlen : n ≤ values.size)
    (read : ∀ i (hi : i < n), values[i]'(hi.trans_le hlen) = sunTauProduct (i+1))
    (factor : d ∣ m)
    (ok : pairCheck values n m code = true) : SunBounds.Collision n d := by
  obtain ⟨i,j,hi,hij,hjn,h⟩ := collision_of_pair values hlen read ok
  exact ⟨i,j,hi,hij,hjn,h.of_dvd (by exact_mod_cast factor)⟩

end SunCollisionChecks

#print axioms SunCollisionChecks.collision_of_pair
#print axioms SunCollisionChecks.collision_of_pair_dvd
#print axioms SunCollisionChecks.block_of_check
