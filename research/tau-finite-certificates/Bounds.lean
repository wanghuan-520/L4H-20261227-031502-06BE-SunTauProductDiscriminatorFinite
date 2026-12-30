import Target
import Mathlib.Data.Nat.Find

namespace SunBounds

def Collision (n m : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
    sunTauProduct i ≡ sunTauProduct j [ZMOD (m : ℤ)]

theorem collision_prevents_separation {n m : ℕ} (h : Collision n m) :
    ¬ sunSeparates n m := by
  rintro ⟨_, separate⟩
  obtain ⟨i, j, hi, hij, hj, heq⟩ := h
  exact separate i j hi hij hj heq

theorem collision_monotone {n n' m : ℕ} (h : Collision n m) (hle : n ≤ n') :
    Collision n' m := by
  obtain ⟨i, j, hi, hij, hj, heq⟩ := h
  exact ⟨i, j, hi, hij, hj.trans hle, heq⟩

theorem upper_bound_and_composite_exclusion {n bound : ℕ}
    (separate : sunSeparates n bound)
    (exclude : ∀ d, 0 < d → d ≤ bound → ¬ d.Prime → Collision n d) :
    ∃ m : ℕ, sunMinModulus n m ∧ m.Prime := by
  classical
  have exists_separator : ∃ d, sunSeparates n d := ⟨bound, separate⟩
  let m := Nat.find exists_separator
  have hm : sunSeparates n m := Nat.find_spec exists_separator
  have least : sunMinModulus n m :=
    ⟨hm, fun _ hd => Nat.find_min' exists_separator hd⟩
  refine ⟨m, least, ?_⟩
  by_contra composite
  exact collision_prevents_separation (exclude m hm.1 (least.2 separate) composite) hm

theorem one : sunMinModulus 1 1 := by
  refine ⟨⟨by decide, ?_⟩, fun d hd => hd.1⟩
  intro i j hi hij hj
  omega

theorem thirty_seven (separate : sunSeparates 37 625)
    (exclude : ∀ d, 0 < d → d < 625 → Collision 37 d) :
    sunMinModulus 37 (5 ^ 4) := by
  change sunMinModulus 37 625
  refine ⟨separate, fun d hd => ?_⟩
  by_contra hn
  exact collision_prevents_separation (exclude d hd.1 (by omega)) hd

end SunBounds

#print axioms SunBounds.upper_bound_and_composite_exclusion
#print axioms SunBounds.one
#print axioms SunBounds.thirty_seven
