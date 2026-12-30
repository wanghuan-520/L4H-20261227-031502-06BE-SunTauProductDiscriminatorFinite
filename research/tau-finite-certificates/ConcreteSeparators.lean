import TauCoefficientCertificate
import SeparatorRecords

namespace SunTauData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_products :
    SunRecords.Data.products = coefficients.map (fun a => a * (a - 1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_length : SunRecords.Data.products.length = 13585 := by
  decide +kernel

theorem read_product (i : ℕ) (hi : i < SunRecords.Data.products.length) :
    SunRecords.Data.products[i] = sunTauProduct (i + 1) := by
  have hb : i < cutoff := by simpa [table_length, cutoff] using hi
  have hname := coefficient_agrees i hb
  have hc : i < coefficients.length := by
    simpa only [table_products, List.length_map] using hi
  simp only [List.getElem?_eq_getElem hc, Option.getD_some] at hname
  have get_eq := congrArg (fun xs : List ℤ => xs[i]?) table_products
  simp only [List.getElem?_eq_getElem hi, List.getElem?_map,
    List.getElem?_eq_getElem hc, Option.map_some, Option.some.injEq] at get_eq
  rw [get_eq, hname, sunTauProduct]

theorem separator_at_end : sunSeparates 13585 13798349 :=
  SunRecords.separates_of_table _
    table_length.ge (fun i hi => read_product i (hi.trans_le table_length.ge))
    (by decide) SunRecords.Data.separator_13585

/-- Verified existence for every prefix in the frozen range. -/
theorem least_exists (n : ℕ) (hn : n ≤ 13585) : ∃ m, sunMinModulus n m := by
  classical
  have nonempty : ∃ m, sunSeparates n m := by
    refine ⟨13798349, separator_at_end.1, ?_⟩
    intro i j hi hij hj
    exact separator_at_end.2 i j hi hij (hj.trans hn)
  exact ⟨Nat.find nonempty, Nat.find_spec nonempty, fun _ h => Nat.find_min' nonempty h⟩

end SunTauData

#print axioms SunTauData.separator_at_end
#print axioms SunTauData.least_exists
