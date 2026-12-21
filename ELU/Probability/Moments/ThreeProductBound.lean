/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
import Mathlib.Tactic.Ring

/-!
# Sums of products in real moment norms

Combine the three terms arising in a bilinear perturbation estimate.
The factors can all be functions of the same random vector.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
  {X Y U V Z : Ω → ℝ} {C r : ℝ}

/-- A product has the product of the two norm bounds at double the order. -/
theorem AllMoments.lpNorm_abs_mul (hx : AllMoments μ X) (hy : AllMoments μ Y)
    (hp : p ≠ ∞) {a b : ℝ}
    (h1 : lpNorm X (2 * p) μ ≤ a) (h2 : lpNorm Y (2 * p) μ ≤ b) :
    lpNorm (fun ω ↦ |X ω * Y ω|) p μ ≤ a * b := by
  have ht := ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hp
  rw [lpNorm_fun_abs (hx.mul hy).integrable.aestronglyMeasurable]
  exact (lpNorm_mul_double (hx _ ht) (hy _ ht)).trans
    (mul_le_mul h1 h2 lpNorm_nonneg (lpNorm_nonneg.trans h1))

/-- A pointwise three-product bound supplies both integrability and
a norm estimate. -/
theorem three_product_bound (hx : AllMoments μ X) (hy : AllMoments μ Y)
    (hu : AllMoments μ U) (hv : AllMoments μ V)
    (hz : AEStronglyMeasurable Z μ)
    (hb : ∀ ω, |Z ω| ≤ |X ω * V ω| + |U ω * Y ω| + C * |X ω * Y ω|)
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hc : 0 ≤ C)
    (h1 : lpNorm X (2 * p) μ ≤ r) (h2 : lpNorm Y (2 * p) μ ≤ r)
    (h3 : lpNorm U (2 * p) μ ≤ C * r) (h4 : lpNorm V (2 * p) μ ≤ C * r) :
    AllMoments μ Z ∧ lpNorm Z p μ ≤ 3 * C * r ^ 2 := by
  have ha := (hx.mul hv).abs
  have hd := (hu.mul hy).abs
  have he := (hx.mul hy).abs
  have hf := ha.add hd
  have hg := hf.add (he.const_mul C)
  refine ⟨hg.of_abs_le hz (.of_forall hb), (lpNorm_mono_real (hg _ ht) hb).trans ?_⟩
  have hxy := hx.lpNorm_abs_mul hy ht h1 h2
  have hcxy : lpNorm (fun ω ↦ C * |X ω * Y ω|) p μ ≤ C * (r * r) := by
    change lpNorm (C • fun ω ↦ |X ω * Y ω|) p μ ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hxy hc
  exact (lpNorm_add_le (hf _ ht) hp).trans ((add_le_add
    ((lpNorm_add_le (ha _ ht) hp).trans (add_le_add (hx.lpNorm_abs_mul hv ht h1 h4)
      (hu.lpNorm_abs_mul hy ht h3 h2))) hcxy).trans_eq (by ring))

end ELU
