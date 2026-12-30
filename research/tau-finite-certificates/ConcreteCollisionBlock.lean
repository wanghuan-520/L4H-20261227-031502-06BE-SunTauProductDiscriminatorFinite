import ConcreteSeparators
import LargeRealBlock
import Mathlib.Data.List.OfFn

namespace SunTauData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem packed_reads :
    List.ofFn (fun i : Fin 13408 => SunRealCollisionBlock.value i.val) =
      SunRecords.Data.products.take 13408 := by
  decide +kernel

theorem collisions_near_last_record :
    ∀ m, 13794253 ≤ m → m < 13798349 → SunBounds.Collision 13408 m := by
  apply SunRealCollisionBlock.collisions
  intro i hi
  have ht : i < SunRecords.Data.products.length := by rw [table_length]; omega
  have hg := congrArg (fun xs : List ℤ => xs[i]?) packed_reads
  rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem ht,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi :
      i < (List.ofFn (fun j : Fin 13408 => SunRealCollisionBlock.value j.val)).length)] at hg
  simpa only [List.getElem_ofFn, Option.some.injEq, read_product i ht] using hg

end SunTauData

#print axioms SunTauData.collisions_near_last_record
