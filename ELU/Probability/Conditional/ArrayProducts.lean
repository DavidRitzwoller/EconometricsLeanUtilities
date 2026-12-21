/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
public import ELU.Probability.Conditional.IndependentSelection

/-!
# Selected products in a centered Gaussian array

Two coordinates may coincide. The row or column covariance factor may
be singular. Selection is allowed to depend on both coordinates, provided
there is an independent comparison rule.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω I J F : Type*} [MeasurableSpace Ω] [Finite I] [Finite J]
  [MeasurableSpace F] {μ : Measure Ω} {X : Ω → J → I → ℝ}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {Y : Ω → F}

/-- Centering identifies each raw product moment with its covariance. -/
theorem GaussianArray.integral_mul (h : GaussianArray μ X A B) (j l : J) (i k : I) :
    (∫ ω, X ω j i * X ω l k ∂μ) = A i k * B j l := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have := h.joint.isProbabilityMeasure
  have hc := h.cov j l i k
  rw [covariance_eq_sub ((h.joint.eval j).eval i).memLp_two
    ((h.joint.eval l).eval k).memLp_two, h.mean, zero_mul, sub_zero] at hc
  exact hc

/-- Switching selection rules for a product of entries in one column.
Only the comparison event must be independent of that column. -/
theorem GaussianArray.selected_product (h : GaussianArray μ X A B) (j : J) (i k : I)
    (hi : IndepFun (fun ω ↦ X ω j) Y μ) (hy : Measurable Y)
    {s : Set F} (hs : MeasurableSet s) {t : Set Ω} (ht : MeasurableSet t) :
    (∫ ω, t.indicator (fun w ↦ X w j i * X w j k) ω ∂μ) =
      A i k * B j j * μ.real (Y ⁻¹' s) +
        ∫ ω, X ω j i * X ω j k * (t.indicator 1 ω - (Y ⁻¹' s).indicator 1 ω) ∂μ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [← h.integral_mul j j i k]
  have hX := h.joint.eval j
  exact integral_selection_replacement hi hX.aemeasurable hy (f := fun x ↦ x i * x k)
    (by fun_prop) hs
    ((hX.eval i).memLp_two.integrable_mul (hX.eval k).memLp_two) ht

end ELU
