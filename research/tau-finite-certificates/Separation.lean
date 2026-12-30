import Target
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Chain

namespace SunRecords

/-- Mark each residue in a natural number bitset, and reject repetitions. -/
private def markDistinct (residues : List ℤ) (seen : ℕ) : Bool :=
  match residues with
  | [] => true
  | x :: xs => !seen.testBit x.toNat &&
      markDistinct xs (seen ||| (1 <<< x.toNat))

private theorem marked_nonnegative {residues : List ℤ} {seen : ℕ}
    (nonnegative : ∀ x ∈ residues, 0 ≤ x)
    (checked : markDistinct residues seen = true) :
    residues.Nodup ∧ ∀ x ∈ residues, seen.testBit x.toNat = false := by
  induction residues generalizing seen with
  | nil => simp
  | cons a rest ih =>
    simp only [markDistinct, Bool.and_eq_true] at checked
    obtain ⟨nodup, avoid⟩ := ih (fun x hx => nonnegative x (List.mem_cons_of_mem _ hx)) checked.2
    refine ⟨List.nodup_cons.mpr ⟨?_, nodup⟩, ?_⟩
    · intro hm
      have h := avoid a hm
      simp [Nat.one_shiftLeft] at h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simpa using checked.1
      · have h := avoid x hx
        exact (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using h)).1

def separatesTable (values : List ℤ) (n m : ℕ) : Bool :=
  markDistinct ((values.take n).map (fun x => x % (m : ℤ))) 0

theorem separates_of_table (values : List ℤ) {n m : ℕ}
    (enough : n ≤ values.length)
    (read : ∀ (i : ℕ) (hi : i < n), values[i]'(hi.trans_le enough) = sunTauProduct (i + 1))
    (positive : 0 < m)
    (checked : separatesTable values n m = true) : sunSeparates n m := by
  let residues := (values.take n).map (fun x => x % (m : ℤ))
  have nonnegative : ∀ x ∈ residues, 0 ≤ x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact Int.emod_nonneg _ (by omega)
  have distinct : residues.Nodup := (marked_nonnegative nonnegative checked).1
  refine ⟨positive, fun i j hi hij hj eq => ?_⟩
  let u : Fin n := ⟨i - 1, by omega⟩
  let v : Fin n := ⟨j - 1, by omega⟩
  have hu : u.val < residues.length := by simp [residues, Nat.min_eq_left enough]
  have hv : v.val < residues.length := by simp [residues, Nat.min_eq_left enough]
  have huv : u.val < v.val := by dsimp [u, v]; omega
  have h : residues[u.val] ≠ residues[v.val] :=
    (List.pairwise_iff_getElem.mp distinct) _ _ hu hv huv
  apply h
  simp only [residues, List.getElem_map, List.getElem_take]
  rw [read _ u.isLt, read _ v.isLt, show u.val + 1 = i by dsimp [u]; omega,
    show v.val + 1 = j by dsimp [v]; omega]
  exact eq

end SunRecords

#print axioms SunRecords.separates_of_table
