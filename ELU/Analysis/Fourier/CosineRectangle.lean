/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerFrequency
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Recovering the probability of an open square from a cosine transform
-/

@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {a T : ℝ}

/-- Joint cosine transform of two real functions. -/
noncomputable def cosinePair (μ : Measure Ω) (X Y : Ω → ℝ) (s t : ℝ) :=
  ∫ ω, cos (s * X ω) * cos (t * Y ω) ∂μ

noncomputable def openSquareProb (μ : Measure Ω) (X Y : Ω → ℝ) (a : ℝ) :=
  μ.real ({ω | |X ω| < a} ∩ {ω | |Y ω| < a})

theorem abs_cos_mul_le_one (u v : ℝ) : |cos u * cos v| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)

variable [IsProbabilityMeasure μ]

theorem abs_cosinePair_le (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (s t : ℝ) :
    |cosinePair μ X Y s t| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const (1 : ℝ))
      (.of_forall fun _ ↦ abs_cos_mul_le_one _ _)).trans ?_)
  simp

theorem measurable_cosinePair (hx : Measurable X) (hy : Measurable Y) :
    Measurable (Function.uncurry (cosinePair μ X Y)) := by
  refine Continuous.measurable (continuous_of_dominated (bound := fun _ ↦ 1)
    (F := fun z : ℝ × ℝ ↦ fun ω ↦ cos (z.1 * X ω) * cos (z.2 * Y ω))
    (fun _ ↦ by fun_prop) (fun _ ↦ .of_forall fun _ ↦ ?_) (integrable_const _)
    (.of_forall fun _ ↦ by fun_prop))
  rw [Real.norm_eq_abs]
  exact abs_cos_mul_le_one _ _

theorem fejerRectangle_cosinePair (hx : Measurable X) (hy : Measurable Y)
    (ha : 0 ≤ a) (ht : 1 ≤ T) :
    fejerRectangle a T (cosinePair μ X Y) =
      ∫ ω, fejerCell a T (X ω) * fejerCell a T (Y ω) ∂μ := by
  let F := fun (z : ℝ × ℝ) (ω : Ω) ↦ fejerWeight a T z.1 * fejerWeight a T z.2 *
    (cos (T ^ 2 * z.1 * X ω) * cos (T ^ 2 * z.2 * Y ω))
  have hi : Integrable (Function.uncurry F) ((fejerUnit.prod fejerUnit).prod μ) := by
    have hw := measurable_fejerWeight a T
    have hp := fejerRatio_nonneg ha
    refine (integrable_const ((fejerRatio a * T ^ 2) ^ 2)).mono' ?_ ?_
    · unfold Function.uncurry F
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae fejerUnit_ae] with z hz
    change ‖F z.1 z.2‖ ≤ _
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, sq (fejerRatio a * T ^ 2)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_mul_le_one _ _)).trans
      (mul_le_mul (abs_fejerWeight ha ht hz.1) (abs_fejerWeight ha ht hz.2)
        (abs_nonneg _) (show 0 ≤ fejerRatio a * T ^ 2 by positivity))
  unfold fejerRectangle cosinePair
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [fejerCell_integral, fejerCell_integral, ← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [F]; ring)

theorem tendsto_fejerRectangle_cosinePair (hx : Measurable X) (hy : Measurable Y)
    (ha : 0 < a) :
    Tendsto (fun T ↦ fejerRectangle a T (cosinePair μ X Y)) atTop
      (𝓝 (openSquareProb μ X Y a)) := by
  have hX : Measurable fun ω ↦ |X ω| := hx.norm
  have hY : Measurable fun ω ↦ |Y ω| := hy.norm
  have hs := (measurableSet_lt hX (measurable_const (a := a))).inter
    (measurableSet_lt hY (measurable_const (a := a)))
  rw [openSquareProb, ← integral_indicator_one hs]
  refine Tendsto.congr' (Eventually.mono (eventually_ge_atTop 1) (fun T ht ↦
      (fejerRectangle_cosinePair hx hy ha.le ht).symm))
    (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (.of_forall fun T ↦ (((measurable_fejerCell a T).comp hx).mul
        ((measurable_fejerCell a T).comp hy)).aestronglyMeasurable)
      (.of_forall fun _ ↦ .of_forall fun _ ↦ ?_) (integrable_const _) (.of_forall fun ω ↦ ?_))
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_fejerCell_le _ _ _)).trans
      (abs_fejerCell_le _ _ _)
  · have h := (tendsto_fejerCell ha (X ω)).mul (tendsto_fejerCell ha (Y ω))
    by_cases h1 : |X ω| < a <;> by_cases h2 : |Y ω| < a <;>
      simpa [indicator, h1, h2] using h

end ELU
