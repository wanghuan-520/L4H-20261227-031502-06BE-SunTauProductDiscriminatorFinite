import Bounds

namespace SunRecords

open SunBounds

/-- A record interval is specified by its largest separated prefix. -/
structure Record where
  last : ℕ
  modulus : ℕ

def Classified (n m : ℕ) : Prop :=
  (n = 1 → m = 1) ∧ (n = 37 → m = 5 ^ 4) ∧
    (n ≠ 1 → n ≠ 37 → m.Prime)

def Result (n : ℕ) : Prop :=
  ∃ m, sunMinModulus n m ∧ Classified n m

/-- Carry the previous endpoint and modulus through a list of record intervals.
For each new record, one collision at the first newly covered prefix suffices
for each modulus from the previous record through the new modulus minus one. -/
def Valid : Record → List Record → Prop
  | _, [] => True
  | prev, rec :: rest =>
    prev.last < rec.last ∧ prev.modulus ≤ rec.modulus ∧
    sunSeparates rec.last rec.modulus ∧
    (∀ m, prev.modulus ≤ m → m < rec.modulus → Collision (prev.last + 1) m) ∧
    (∀ n, prev.last < n → n ≤ rec.last → Classified n rec.modulus) ∧
    Valid rec rest

private theorem separate_prefix {n k m : ℕ} (h : sunSeparates k m) (hn : n ≤ k) :
    sunSeparates n m :=
  ⟨h.1, fun i j hi hij hj => h.2 i j hi hij (hj.trans hn)⟩

def endpoint : Record → List Record → Record
  | prev, [] => prev
  | _, rec :: rest => endpoint rec rest

/-- At the end of the recorded intervals every positive prefix has its exact
least modulus, with the classification checked at that modulus. -/
theorem assemble (prev : Record) (records : List Record)
    (valid : Valid prev records)
    (covered : ∀ n, 1 ≤ n → n ≤ prev.last → Result n)
    (excluded : ∀ m, m < prev.modulus → ¬ sunSeparates (prev.last + 1) m) :
    ∀ n, 1 ≤ n → n ≤ (endpoint prev records).last → Result n := by
  induction records generalizing prev with
  | nil => exact covered
  | cons rec rest ih =>
    rcases valid with ⟨hlast, _, sep, collisions, kind, next⟩
    have below (m : ℕ) (hm : m < rec.modulus) :
        ¬ sunSeparates (prev.last + 1) m := by
      by_cases h : m < prev.modulus
      · exact excluded m h
      · exact collision_prevents_separation (collisions m (Nat.le_of_not_gt h) hm)
    have coverRec (n : ℕ) (hn : 1 ≤ n) (hrec : n ≤ rec.last) : Result n := by
      by_cases hp : n ≤ prev.last
      · exact covered n hn hp
      · refine ⟨rec.modulus, ⟨separate_prefix sep hrec, ?_⟩, kind n (by omega) hrec⟩
        intro m hm
        exact Nat.le_of_not_gt fun lt => below m lt (separate_prefix hm (by omega))
    have excludeRec (m : ℕ) (hm : m < rec.modulus) :
        ¬ sunSeparates (rec.last + 1) m :=
      fun h => below m hm (separate_prefix h (by omega))
    exact ih rec next coverRec excludeRec

/-- Start with a vacuous prefix and the impossible modulus zero. -/
theorem frozen_of_records (records : List Record)
    (valid : Valid ⟨0, 1⟩ records)
    (hlast : 13585 ≤ (endpoint ⟨0, 1⟩ records).last) :
    wishpool_target_prop := by
  intro n hn hn'
  exact assemble ⟨0, 1⟩ records valid (fun _ hl hu => by simp at hu; omega)
    (fun m hm h => by simp at hm; have := h.1; omega) n hn (hn'.trans hlast)

end SunRecords

#print axioms SunRecords.frozen_of_records
