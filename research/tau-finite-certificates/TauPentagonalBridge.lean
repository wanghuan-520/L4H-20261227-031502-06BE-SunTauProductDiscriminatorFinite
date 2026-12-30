/-
Copyright © 2026 Mikhail Hogrefe (adapted Azurite portions).
The qPoch stability proof and the use of coefficientwise eventual equality
are adapted from Mikhail Hogrefe, Azurite (Apache-2.0),
Azurite/Theory/RamanujanTau/{Jacobi,Product}.lean, d86475d4069cf6e93f8d4941e500b38c6b94cb9d.
-/
import Target
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.Tactic

open Filter
open scoped BigOperators

namespace SunTauCertificate

open Polynomial

/-- Product of the first `M` Euler factors. -/
noncomputable def qPoch (M : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range M, (1 - X ^ (i + 1))

theorem qPoch_eq_Icc (M : ℕ) :
    qPoch M = ∏ d ∈ Finset.Icc 1 M, (1 - X ^ d : ℤ[X]) := by
  induction M with
  | zero => simp [qPoch]
  | succ M ih =>
    rw [qPoch, Finset.prod_range_succ, ← qPoch, ih, Finset.prod_Icc_succ_top (by omega)]

theorem sunTau_eq_prevCoeff {k : ℕ} (hk : 0 < k) :
    sunTau k = (∏ d ∈ Finset.Icc 1 k, ((1 : ℤ[X]) - X ^ d) ^ 24).coeff (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [sunTau, coeff_X_mul]

private theorem X_pow_dvd_qPoch_sub {M K : ℕ} (h : M ≤ K) :
    (X : ℤ[X]) ^ (M + 1) ∣ qPoch K - qPoch M := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ K hMK ih =>
    have hs : qPoch (K + 1) = qPoch K * (1 - X ^ (K + 1)) := Finset.prod_range_succ _ _
    rw [hs, show qPoch K * (1 - X ^ (K + 1)) - qPoch M =
      (qPoch K - qPoch M) - qPoch K * X ^ (K + 1) by ring]
    exact dvd_sub ih (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _)

open PowerSeries in
private theorem coeff_qPoch (M j : ℕ) (hj : j ≤ M) :
    coeff j ((qPoch M : Polynomial ℤ) : PowerSeries ℤ) = coeff j (pentagonalSeries ℤ) := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (coeff_prod_one_sub_X_pow_eventually_eq ℤ j)
  set K := max M (s₀.sup id + 1)
  have hsub : s₀ ⊆ Finset.range K := fun i hi => Finset.mem_range.2
    (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _))
  have h1 := hs₀ _ hsub
  have h2 : ((qPoch K : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ n ∈ Finset.range K, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ) := by
    have hmap := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (fun i => (1 - Polynomial.X ^ (i + 1) : Polynomial ℤ)) (Finset.range K)
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X] at hmap
    exact hmap
  obtain ⟨c, hc⟩ := X_pow_dvd_qPoch_sub (le_max_left M (s₀.sup id + 1))
  have h4 : (qPoch M).coeff j = (qPoch K).coeff j := by
    have he := congrArg (fun p : Polynomial ℤ => p.coeff j) hc
    simp [Polynomial.coeff_X_pow_mul', show ¬(M + 1 ≤ j) by omega] at he
    linarith
  rw [Polynomial.coeff_coe, h4, ← Polynomial.coeff_coe, h2, h1]

/-- Coefficient interface for a scalable certificate, without importing
modular-form analysis or the Azurite execution engine. -/
theorem sunTau_eq_pentagonal_coeff (k : ℕ) :
    sunTau k = PowerSeries.coeff k
      (PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 24) := by
  have ht : sunTau k = (X * qPoch k ^ 24).coeff k := by
    rw [sunTau, qPoch_eq_Icc, Finset.prod_pow]
  rw [ht]
  have hd : (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) ∣
      ((qPoch k : Polynomial ℤ) : PowerSeries ℤ) - PowerSeries.pentagonalSeries ℤ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, coeff_qPoch k j (by omega), sub_self]
  have hd2 : (PowerSeries.X : PowerSeries ℤ) ^ (k + 1 + 1) ∣
      PowerSeries.X * ((qPoch k : Polynomial ℤ) : PowerSeries ℤ) ^ 24 -
        PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 24 := by
    rw [pow_succ', ← mul_sub]
    exact mul_dvd_mul_left _ (hd.trans (sub_dvd_pow_sub_pow _ _ 24))
  have he := PowerSeries.X_pow_dvd_iff.mp hd2 k (by omega)
  rw [map_sub, sub_eq_zero] at he
  rw [← he, ← Polynomial.coeff_coe]
  simp

#print axioms sunTau_eq_prevCoeff
#print axioms sunTau_eq_pentagonal_coeff

end SunTauCertificate
