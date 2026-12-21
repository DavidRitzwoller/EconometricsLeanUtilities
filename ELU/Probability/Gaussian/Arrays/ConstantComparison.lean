/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.ConstantNoise
public import ELU.Probability.Gaussian.Likelihood.VarianceInflation
public import ELU.Probability.Distributions.MixtureComparison
import ELU.Algebra.Projections.CenteredCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Replacing the variance along the constant directions

The covariance on the orthogonal complement is unchanged. A
conditional comparison only pays for the number of copies.
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
namespace ELU

variable {D I : Type*} {n : ℕ} {a b : ℝ}

theorem remove_constant_psd {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef)
    (h : ∀ i, ∑ j, A i j = a) : (A - a • meanProjection n).PosSemidef := by
  have he : A - a • meanProjection n = centeringMatrix n * A * (centeringMatrix n)ᵀ := by
    ext i j
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    have hc : ∑ k, A k j = a := by
      have hs (k : Fin n) : A k j = A j k := ha.isHermitian.apply j k
      simp only [hs, h]
    have ht := centered_entry_sub A i j
    simp only [h, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, meanProjection, Matrix.of_apply]
    field_simp at ht ⊢
    linarith
  rw [he]
  exact centering_posSemidef _ ha

variable [Fintype D] [Fintype I] [DecidableEq I]

theorem integrable_array_section (A B : Matrix I I ℝ) {E : Set (D → I → ℝ)} (he : MeasurableSet E) :
    Integrable (fun x ↦ (centeredArrayLaw D B).real ((fun y ↦ x + y) ⁻¹' E))
      (centeredArrayLaw D A) := by
  have := centeredArrayLaw_probability D A
  have := centeredArrayLaw_probability D B
  have hm : Measurable (fun z : (D → I → ℝ) × (D → I → ℝ) ↦ z.1 + z.2) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_measure_prodMk_left (ν := centeredArrayLaw D B)
      (hm he)).ennreal_toReal.aestronglyMeasurable ?_
  exact .of_forall fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

theorem constant_noise_distance [Nonempty D]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hn : 0 < n) (hb : 0 < b)
    (ha : b ≤ a) (hd : a / b - 1 ≤ 2 / (Fintype.card D : ℝ) ^ 2)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    |(centeredArrayLaw D (A + a • meanProjection n)).real E -
      (centeredArrayLaw D (A + b • meanProjection n)).real E| ≤
      √(1 / (Fintype.card D : ℝ) ^ 3) := by
  have h₀ := hb.le.trans ha
  have := centeredArrayLaw_probability D A
  rw [centeredArrayLaw_add_real hA ((meanProjection_psd _).smul h₀) he,
    centeredArrayLaw_add_real hA ((meanProjection_psd _).smul hb.le) he]
  refine abs_integral_sub_le (integrable_array_section _ _ he)
    (integrable_array_section _ _ he) fun z ↦ ?_
  have ht : MeasurableSet ((fun y ↦ z + y) ⁻¹' E) :=
    he.preimage (show Measurable fun y ↦ z + y by fun_prop)
  rw [← meanPrior_law D n h₀, ← meanPrior_law D n hb.le,
    measureReal_def, measureReal_def, Measure.map_apply (measurable_constantColumns _) ht,
    Measure.map_apply (measurable_constantColumns _) ht]
  have hr : a / (n : ℝ) / (b / n) = a / b := by field_simp
  exact diffuse_variance_event (a := a / n) (b := b / n) (by positivity)
    (div_le_div_of_nonneg_right ha (by positivity)) (by rwa [hr])
    (ht.preimage (measurable_constantColumns (Fin n)))

end ELU
