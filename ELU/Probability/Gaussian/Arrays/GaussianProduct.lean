/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Finite products of Gaussian laws

Independent coordinates may be vector-valued and singular. The covariance
identity applies to arbitrary square-integrable real functions of one coordinate.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E] (μ : ι → Measure E)

/-- The product of finitely many Gaussian laws on a separable real Banach space
is Gaussian on the space of functions with the product sigma-field. -/
theorem isGaussian_pi [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [∀ i, IsGaussian (μ i)] :
    IsGaussian (Measure.pi μ) := by
  have hi : iIndepFun (fun i (x : ι → E) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have h : HasGaussianLaw id (Measure.pi μ) :=
    hi.hasGaussianLaw fun i ↦ (measurePreserving_eval μ i).hasLaw.hasGaussianLaw
  simpa only [Measure.map_id] using h.isGaussian_map

/-- Product-coordinate covariance distinguishes equal and different indices.
The maps may coincide and no centering is needed. -/
theorem covariance_pi_eval [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)]
    (f g : E → ℝ) (i j : ι) (hf : MemLp f 2 (μ i)) (hg : MemLp g 2 (μ j)) :
    cov[fun x ↦ f (x i), fun x ↦ g (x j); Measure.pi μ] =
      if i = j then cov[f, g; μ i] else 0 := by
  split
  · next he =>
      subst j
      have h := measurePreserving_eval μ i
      rw [← h.map_eq] at hf hg ⊢
      exact (covariance_map_fun hf.aestronglyMeasurable hg.aestronglyMeasurable
        h.measurable.aemeasurable).symm
  · next he =>
      have hi : iIndepFun (fun k (x : ι → E) ↦ x k) (Measure.pi μ) :=
        iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
      have h := (hi.indepFun he).comp₀ (φ := f) (ψ := g) (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable
        (by change AEMeasurable f ((Measure.pi μ).map (Function.eval i))
            rw [(measurePreserving_eval μ i).map_eq]
            exact hf.aemeasurable)
        (by change AEMeasurable g ((Measure.pi μ).map (Function.eval j))
            rw [(measurePreserving_eval μ j).map_eq]
            exact hg.aemeasurable)
      exact h.covariance_eq_zero (hf.comp_measurePreserving (measurePreserving_eval μ i))
        (hg.comp_measurePreserving (measurePreserving_eval μ j))

/-- Coordinate covariance for a product of standard real Gaussian laws. -/
theorem covariance_standardGaussian_pi [DecidableEq ι] (i j : ι) :
    cov[fun x ↦ x i, fun x ↦ x j; Measure.pi (fun _ : ι ↦ gaussianReal 0 1)] =
      if i = j then 1 else 0 := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by simp)
  simpa only [id_eq, covariance_self h.aemeasurable, variance_id_gaussianReal, NNReal.coe_one]
    using covariance_pi_eval (fun _ : ι ↦ gaussianReal 0 1) id id i j h h

end ELU
