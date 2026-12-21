/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.EmpiricalCDF
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Generalized inverse of the empirical distribution function
-/

@[expose] public section
open MeasureTheory Set
namespace ELU

variable {I : Type*} [Fintype I] {z x : ℝ} {X : I → ℝ}

/-- Smallest threshold at which the empirical fraction is at least z,
with ties counted in full. -/
noncomputable def empiricalQuantile (X : I → ℝ) (z : ℝ) :=
  sInf {x | z ≤ empiricalCDF X x}

theorem empiricalQuantile_bddBelow (X : I → ℝ) (hz : 0 < z) :
    BddBelow {x | z ≤ empiricalCDF X x} := by
  obtain ⟨a,ha⟩ := (Set.finite_range X).bddBelow
  refine ⟨a, fun y hy ↦ le_of_not_gt fun h ↦ ?_⟩
  have he := empiricalCDF_zero (X := X) (x := y)
    (fun i ↦ h.trans_le (ha (Set.mem_range_self i)))
  exact hz.not_ge (le_trans hy he.le)

theorem empiricalQuantile_le (hz : 0 < z) (hx : z ≤ empiricalCDF X x) :
    empiricalQuantile X z ≤ x :=
  csInf_le (empiricalQuantile_bddBelow X hz) hx

variable [Nonempty I]

theorem empiricalQuantile_nonempty (X : I → ℝ) (hz : z ≤ 1) :
    {x | z ≤ empiricalCDF X x}.Nonempty := by
  obtain ⟨a,ha⟩ := (Set.finite_range X).bddAbove
  exact ⟨a, hz.trans_eq (empiricalCDF_one fun i ↦ ha (Set.mem_range_self i)).symm⟩

theorem le_empiricalQuantile (hz : z ≤ 1) (hx : empiricalCDF X x < z) :
    x ≤ empiricalQuantile X z := by
  apply le_csInf (empiricalQuantile_nonempty X hz)
  exact fun y hy ↦ le_of_not_gt fun h ↦ hx.not_ge (le_trans hy (empiricalCDF_mono X h.le))

theorem empiricalQuantile_lt_iff (hz : z ∈ Ioc (0 : ℝ) 1) :
    empiricalQuantile X z < x ↔ ∃ q : ℚ, q < x ∧ z ≤ empiricalCDF X q := by
  constructor
  · intro h
    obtain ⟨q,hq,hx⟩ := exists_rat_btwn h
    exact ⟨q, hx, le_of_not_gt fun hc ↦ hq.not_ge (le_empiricalQuantile hz.2 hc)⟩
  · rintro ⟨q,hq,hc⟩
    exact (empiricalQuantile_le hz.1 hc).trans_lt hq

theorem measurable_empiricalQuantile {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → I → ℝ}
    (hm : ∀ i, Measurable (fun ω ↦ Y ω i)) (hz : z ∈ Ioc (0 : ℝ) 1) :
    Measurable (fun ω ↦ empiricalQuantile (Y ω) z) := by
  apply measurable_of_Iio
  intro x
  have he : (fun ω ↦ empiricalQuantile (Y ω) z) ⁻¹' Iio x =
      ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < x), {ω | z ≤ empiricalCDF (Y ω) q} := by
    ext ω
    simp only [mem_preimage, mem_Iio, empiricalQuantile_lt_iff hz, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le measurable_const (measurable_empiricalCDF hm q)

end ELU
