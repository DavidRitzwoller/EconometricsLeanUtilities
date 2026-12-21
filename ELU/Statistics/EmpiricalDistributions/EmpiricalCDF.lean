/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Empirical distribution functions of a finite family
-/

@[expose] public section
open MeasureTheory Finset Set
namespace ELU

variable {I : Type*} [Fintype I] {x y : ℝ}

/-- Every label contributes once, even when several observations coincide. -/
noncomputable def empiricalCDF (X : I → ℝ) (x : ℝ) :=
  (∑ i, if X i ≤ x then (1 : ℝ) else 0) / Fintype.card I

theorem empiricalCDF_mono (X : I → ℝ) : Monotone (empiricalCDF X) := by
  intro x y h
  unfold empiricalCDF
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (by positivity)
  by_cases hi : X i ≤ x
  · rw [ite_eq_left hi, ite_eq_left (hi.trans h)]
  · rw [ite_eq_right hi]
    split <;> norm_num

theorem empiricalCDF_nonneg (X : I → ℝ) (x : ℝ) : 0 ≤ empiricalCDF X x := by
  exact div_nonneg (sum_nonneg fun _ _ ↦ by split <;> norm_num) (Nat.cast_nonneg _)

theorem empiricalCDF_zero {X : I → ℝ} (h : ∀ i, x < X i) : empiricalCDF X x = 0 := by
  simp [empiricalCDF, fun i ↦ not_le.mpr (h i)]

theorem empiricalCDF_one [Nonempty I] {X : I → ℝ} (h : ∀ i, X i ≤ x) :
    empiricalCDF X x = 1 := by
  simp [empiricalCDF, h]

theorem empiricalCDF_div (X : I → ℝ) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    empiricalCDF (fun i ↦ X i / a) x = empiricalCDF X (x * a) := by
  simp only [empiricalCDF, div_le_iff₀ ha]

theorem measurable_empiricalCDF {Ω : Type*} [MeasurableSpace Ω] {X : Ω → I → ℝ}
    (hm : ∀ i, Measurable (fun ω ↦ X ω i)) (x : ℝ) :
    Measurable (fun ω ↦ empiricalCDF (X ω) x) := by
  unfold empiricalCDF
  refine (Finset.measurable_fun_sum _ fun i _ ↦ ?_).div_const _
  exact Measurable.ite (measurableSet_le (hm i) measurable_const) measurable_const measurable_const

end ELU
