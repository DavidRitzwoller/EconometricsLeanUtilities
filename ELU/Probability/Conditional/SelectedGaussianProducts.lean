/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.EventCovariance
public import ELU.Probability.Gaussian.Arrays.GaussianVector
public import ELU.Probability.Gaussian.Moments.GaussianMoments
import ELU.Probability.Moments.AllMoments
import Mathlib.Tactic.Ring

/-!
# Covariance of independently screened Gaussian products

Both selections come from one independent random element. Their
dependence enters through an intersection and a covariance of events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω I F : Type*} [MeasurableSpace Ω] [Finite I] [MeasurableSpace F]
  {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → F} {A : Matrix I I ℝ}

theorem GaussianVector.product_mean (h : GaussianVector μ X A) (i j : I) :
    (∫ ω, X ω i * X ω j ∂μ) = A i j := by
  let := Fintype.ofFinite I
  have := h.joint.isProbabilityMeasure
  rw [← h.cov, covariance_eq_sub (h.joint.eval i).memLp_two (h.joint.eval j).memLp_two,
    h.mean, zero_mul, sub_zero]
  rfl

/-- Wick contraction after independent selection. Indices may coincide. -/
theorem GaussianVector.selected_product_covariance (h : GaussianVector μ X A)
    (hi : IndepFun X Y μ) (hy : Measurable Y) {S T : Set F}
    (hs : MeasurableSet S) (ht : MeasurableSet T) (i j k l : I) :
    cov[(Y ⁻¹' S).indicator (fun ω ↦ X ω i * X ω j),
      (Y ⁻¹' T).indicator (fun ω ↦ X ω k * X ω l); μ] =
      (A i k * A j l + A i l * A j k) * μ.real ((Y ⁻¹' S) ∩ (Y ⁻¹' T)) +
      A i j * A k l * eventCov μ (Y ⁻¹' S) (Y ⁻¹' T) := by
  let := Fintype.ofFinite I
  have := h.joint.isProbabilityMeasure
  have hm (u v : I) : MemLp (fun ω ↦ X ω u * X ω v) 2 μ :=
    ((allMoments_gaussian (h.joint.eval u)).mul
      (allMoments_gaussian (h.joint.eval v))) 2 (by simp)
  rw [cov_indep_selection hi h.joint.aemeasurable hy (f := fun x ↦ x i * x j)
    (g := fun x ↦ x k * x l) (by fun_prop) (by fun_prop) (hm i j) (hm k l) hs ht,
    h.product_mean, h.product_mean, eventCov]
  have he := gaussian_fourth_mixed h.joint h.mean i j k l
  simp only [h.cov, mul_assoc] at he
  simp only [mul_assoc, he]
  ring

end ELU
