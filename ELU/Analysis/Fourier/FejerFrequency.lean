/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerCellTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform bound for a rectangle test in frequency space
-/

@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
namespace ELU

noncomputable abbrev fejerUnit := (volume : Measure ℝ).restrict (Ioc 0 1)

noncomputable def fejerRectangle (a T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z, fejerWeight a T z.1 * fejerWeight a T z.2 * f (T ^ 2 * z.1) (T ^ 2 * z.2)
    ∂fejerUnit.prod fejerUnit

noncomputable def fejerRatio (a : ℝ) := 2 * (a + 1) / fejerMass

theorem fejerRatio_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ fejerRatio a :=
  div_nonneg (by positivity) fejerMass_pos.le

/-- Product of the two univariate frequency majorants. -/
noncomputable def rectangleCost (a : ℝ) :=
  (fejerRatio a * (∫ u : ℝ, (1 + u ^ 2)⁻¹)) ^ 2

theorem rectangleCost_nonneg (a : ℝ) : 0 ≤ rectangleCost a := sq_nonneg _

variable {a T K : ℝ} {f g : ℝ → ℝ → ℝ}

theorem fejerUnit_ae :
    ∀ᵐ z ∂fejerUnit.prod fejerUnit, z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Ioc (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))

theorem fejerRectangle_integrable (ha : 0 ≤ a) (ht : 1 ≤ T)
    (hm : Measurable (Function.uncurry f)) (hb : ∀ s t, |f s t| ≤ K) :
    Integrable (fun z ↦ fejerWeight a T z.1 * fejerWeight a T z.2 *
      f (T ^ 2 * z.1) (T ^ 2 * z.2)) (fejerUnit.prod fejerUnit) := by
  have hv : Measurable fun z : ℝ × ℝ ↦ f (T ^ 2 * z.1) (T ^ 2 * z.2) :=
    hm.comp (show Measurable fun z : ℝ × ℝ ↦ (T ^ 2 * z.1, T ^ 2 * z.2) by fun_prop)
  have hw := measurable_fejerWeight a T
  have hp := fejerRatio_nonneg ha
  refine (integrable_const ((fejerRatio a * T ^ 2) ^ 2 * K)).mono'
    ((hw.comp measurable_fst |>.mul (hw.comp measurable_snd)).mul hv).aestronglyMeasurable ?_
  filter_upwards [fejerUnit_ae] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_mul, sq (fejerRatio a * T ^ 2)]
  exact mul_le_mul (mul_le_mul (abs_fejerWeight ha ht hz.1) (abs_fejerWeight ha ht hz.2)
    (abs_nonneg _) (show 0 ≤ fejerRatio a * T ^ 2 by positivity))
    (hb _ _) (abs_nonneg _) (by positivity)

theorem fejerRectangle_le (ha : 0 ≤ a) (ht : 1 ≤ T) (hk : 0 ≤ K)
    (hb : ∀ s t, |f s t| ≤ K * (1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) :
    |fejerRectangle a T f| ≤ rectangleCost a * K := by
  let p := fun u : ℝ ↦ fejerRatio a * (T ^ 2 * (1 + (T ^ 2 * u) ^ 2)⁻¹)
  have hT : 0 < T ^ 2 := by have := zero_lt_one.trans_le ht; positivity
  have hp := fejerRatio_nonneg ha
  have hi : Integrable p fejerUnit :=
    (((integrable_inv_one_add_sq.comp_mul_left' hT.ne').const_mul _).const_mul _).integrableOn
  have hn (u : ℝ) : 0 ≤ p u := by unfold p; positivity
  have hu : (∫ u, p u ∂fejerUnit) ≤ fejerRatio a * (∫ u : ℝ, (1 + u ^ 2)⁻¹) := by
    unfold p
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_scaled_majorant_le integrable_inv_one_add_sq (fun t ↦ by positivity) hT) hp
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) ((hi.mul_prod hi).mul_const K)
      ?_).trans ?_)
  · filter_upwards [fejerUnit_ae] with z hz
    rw [abs_mul, abs_mul]
    have hz1 : |fejerWeight a T z.1| ≤ fejerRatio a * T ^ 2 := abs_fejerWeight ha ht hz.1
    have hz2 : |fejerWeight a T z.2| ≤ fejerRatio a * T ^ 2 := abs_fejerWeight ha ht hz.2
    refine (mul_le_mul (mul_le_mul hz1 hz2 (abs_nonneg _) (by positivity))
      (hb _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold p
    ring
  · rw [integral_mul_const, integral_prod_mul, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg hn) hu 2) hk

end ELU
