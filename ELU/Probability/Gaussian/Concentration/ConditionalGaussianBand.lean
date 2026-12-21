/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.SectionComparison
public import ELU.Probability.Gaussian.Concentration.GaussianBand
public import ELU.Probability.Gaussian.Arrays.GaussianVector

/-!
# Boundary bands for Gaussian linear forms with random coefficients
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
namespace ELU

variable {Ω E I : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype I]
  {μ : Measure Ω} {X : Ω → E} {Y : Ω → I → ℝ} {A : Matrix I I ℝ}
  {w q α : ℝ}

theorem GaussianVector.linear_band (h : GaussianVector μ Y A)
    (u : I → ℝ) (m δ : ℝ) (hw : 0 < w) (ha : 0 < α)
    (hv : 0 < u ⬝ᵥ (A *ᵥ u)) (hq : 3 * w ≤ q * √(u ⬝ᵥ (A *ᵥ u))) :
    μ.real {ω | |(|m + u ⬝ᵥ Y ω| - δ)| ≤ w} ≤
      2 * min q (α * μ.real {ω | δ ≤ |m + u ⬝ᵥ Y ω|} + (1 + α⁻¹) * q ^ 2) := by
  have hm : AEMeasurable (fun ω ↦ u ⬝ᵥ Y ω) μ :=
    (show Measurable (fun y ↦ u ⬝ᵥ y) by unfold dotProduct; fun_prop).comp_aemeasurable
      h.joint.aemeasurable
  have he : μ.map (fun ω ↦ m + u ⬝ᵥ Y ω) = gaussianReal m (u ⬝ᵥ (A *ᵥ u)).toNNReal := by
    rw [← Function.comp_def (m + ·) (fun ω ↦ u ⬝ᵥ Y ω),
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm, h.linear_map,
      gaussianReal_map_const_add, zero_add]
  have ht := gaussian_absolute_band m δ hv hw ha hq
  have hb : MeasurableSet {x : ℝ | |(|x| - δ)| ≤ w} :=
    measurableSet_le (measurable_id.norm.sub_const δ).norm measurable_const
  have hr : MeasurableSet {x : ℝ | δ ≤ |x|} := measurableSet_le measurable_const measurable_id.norm
  rw [← he, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable (hm.const_add m) hb,
    Measure.map_apply_of_aemeasurable (hm.const_add m) hr] at ht
  exact ht

/-- The conditional variance need only be bounded below off an exceptional
set of first inputs. The comparison uses the unconditional tail itself. -/
theorem GaussianVector.random_linear_band (h : GaussianVector μ Y A)
    (hx : AEMeasurable X μ) (hi : IndepFun X Y μ)
    {u : E → I → ℝ} {m : E → ℝ} (hu : Measurable u) (hm : Measurable m)
    {S : Set E} (hs : MeasurableSet S) (δ : ℝ) (hw : 0 < w) (ha : 0 < α) (hq : 0 ≤ q)
    (hv : ∀ x ∉ S, 0 < u x ⬝ᵥ (A *ᵥ u x) ∧ 3 * w ≤ q * √(u x ⬝ᵥ (A *ᵥ u x))) :
    μ.real {ω | |(|m (X ω) + u (X ω) ⬝ᵥ Y ω| - δ)| ≤ w} ≤
      2 * min q (α * μ.real {ω | δ ≤ |m (X ω) + u (X ω) ⬝ᵥ Y ω|} +
        (1 + α⁻¹) * q ^ 2) + μ.real (X ⁻¹' S) := by
  have := h.joint.isProbabilityMeasure
  let f (z : E × (I → ℝ)) := m z.1 + u z.1 ⬝ᵥ z.2
  have hf : Measurable f := by unfold f dotProduct; fun_prop
  have ht (a b : ℝ) := indep_section_affine (a := a) (b := b) hx h.joint.aemeasurable hi
    (fun z ↦ |(|f z| - δ)| ≤ w) (fun z ↦ δ ≤ |f z|)
    (measurableSet_le (hf.norm.sub_const δ).norm measurable_const)
    (measurableSet_le measurable_const hf.norm) hs
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← min_add_add_right]
  apply le_min
  · have hl := ht (a := 0) (b := 2 * q) le_rfl (by positivity) (fun x hs' ↦ by
      rw [zero_mul, zero_add]
      exact (h.linear_band (u x) (m x) δ hw ha (hv x hs').1 (hv x hs').2).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
    rw [zero_mul, zero_add] at hl
    exact hl
  rw [mul_add, ← mul_assoc]
  exact ht (2 * α) (2 * ((1 + α⁻¹) * q ^ 2)) (by positivity) (by positivity) (fun x hs' ↦ by
    rw [mul_assoc 2 α, ← mul_add]
    exact (h.linear_band (u x) (m x) δ hw ha (hv x hs').1 (hv x hs').2).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))

end ELU
