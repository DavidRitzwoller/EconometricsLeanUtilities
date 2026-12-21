/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform cubic cumulant bound for independent weighted sums

The coefficients need not be positive. The input bound is checked on a
fixed interval and the output interval depends on the largest coefficient.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {r C : ℝ}

/-- Local quadratic log moment expansion, with an explicit integrability clause. -/
def CubicCgf (μ : Measure Ω) (X : Ω → ℝ) (r C : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ r → Integrable (fun ω ↦ exp (t * X ω)) μ ∧
    |cgf X μ t - t ^ 2 / 2| ≤ C * |t| ^ 3

/-- The expansion transfers under equality in law. -/
theorem CubicCgf.identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Y : Ω' → ℝ}
    (h : CubicCgf μ X r C) (he : IdentDistrib X Y μ ν) : CubicCgf ν Y r C := by
  intro t ht
  obtain ⟨hi, hb⟩ := h t ht
  rw [← mgf_pos_iff, cgf, ← mgf_congr_identDistrib he]
  exact ⟨mgf_pos hi, hb⟩

/-- The finite weighted expansion at unit sum of squared coefficients. -/
theorem cubicCgf_weighted [Fintype J] {Z : J → Ω → ℝ} (hz : iIndepFun Z μ)
    (hm : ∀ j, AEMeasurable (Z j) μ) (hc : 0 ≤ C) (h : ∀ j, CubicCgf μ (Z j) r C)
    (w : J → ℝ) (hw : ∑ j, w j ^ 2 = 1) {a : ℝ} (ha : ∀ j, |w j| ≤ a)
    {t : ℝ} (ht : a * |t| ≤ r) :
    Integrable (fun ω ↦ exp (t * (∑ j, w j * Z j ω))) μ ∧
      |cgf (fun ω ↦ ∑ j, w j * Z j ω) μ t - t ^ 2 / 2| ≤ C * |t| ^ 3 * a := by
  have := hz.isProbabilityMeasure
  let Y := fun j ω ↦ w j * Z j ω
  have hy : iIndepFun Y μ := hz.comp (fun j z ↦ w j * z) (by fun_prop)
  have hym (j : J) : AEMeasurable (Y j) μ := (hm j).const_mul _
  have hu (j : J) : |w j * t| ≤ r := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)).trans ht
  have hi (j : J) : Integrable (fun ω ↦ exp (t * Y j ω)) μ := by
    rw [← mgf_pos_iff]
    unfold Y
    rw [mgf_const_mul]
    exact mgf_pos (h j _ (hu j)).1
  have he : (fun ω ↦ ∑ j, w j * Z j ω) = ∑ j, Y j := by
    ext ω
    simp only [Finset.sum_apply, Y]
  constructor
  · apply (mgf_pos_iff (X := fun ω ↦ ∑ j, w j * Z j ω) (t := t)).mp
    rw [he, hy.mgf_sum₀ hym]
    exact prod_pos fun j _ ↦ mgf_pos (hi j)
  · rw [he, hy.cgf_sum₀ hym (fun j _ ↦ hi j)]
    have ht' : ∑ j, (w j * t) ^ 2 / 2 = t ^ 2 / 2 := by
      simp only [mul_pow, div_eq_mul_inv, ← Finset.sum_mul, hw, one_mul]
    rw [← ht', ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, C * |t| ^ 3 * a * w j ^ 2 := by
        refine sum_le_sum fun j _ ↦ ?_
        have hj := (h j _ (hu j)).2
        unfold Y
        rw [cgf, mgf_const_mul]
        refine hj.trans ?_
        rw [abs_mul, mul_pow, pow_succ |w j| 2, sq_abs]
        calc
          _ = C * |t| ^ 3 * |w j| * w j ^ 2 := by ring
          _ ≤ _ := by gcongr; exact ha j
      _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

end ELU
