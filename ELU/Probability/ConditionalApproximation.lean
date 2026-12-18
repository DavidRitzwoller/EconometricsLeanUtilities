/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Convergence
public import ELU.Probability.ConditionalLaw

/-!
# A target for conditional Gaussian approximation on varying sample spaces

This predicate describes the desired conditional-distribution conclusion for
an arbitrary real statistic. It is not a model-assumption bundle and does not
prove the paper's CLT. Both the statistic and conditioning variable are required
to be measurable so that the conditional kernel has its intended interpretation.

The supplied statistic would later be the paper's normalized estimator error.
Its construction, scale positivity, and Gaussian approximation remain open.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ELU

variable {Ω L : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (L n)]

/-- A measurable real statistic has asymptotically standard Gaussian conditional
laws when its full conditional CDF distance tends to zero in probability.
The sample and latent-information spaces may both vary with sample size. -/
structure ArrayConditionalGaussianApproximation
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ) (Z : (n : ℕ) → Ω n → L n) : Prop where
  measurable_statistic : ∀ n, Measurable (X n)
  measurable_information : ∀ n, Measurable (Z n)
  distance_tendsto_zero : ArrayTendstoInProbabilityZero μ
    (fun n ω ↦ kernelCdfDistance (condDistrib (X n) (Z n) (μ n))
      (gaussianReal 0 1) (Z n ω))

/-- Under the explicit measurability premises, the target predicate is exactly
the tail-event definition of convergence in probability of the all-real CDF distance. -/
theorem array_conditional_gaussian_iff_tails
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ) (Z : (n : ℕ) → Ω n → L n)
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n)) :
    ArrayConditionalGaussianApproximation μ X Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto
        (fun n ↦ μ n {ω | ε ≤ kernelCdfDistance (condDistrib (X n) (Z n) (μ n))
          (gaussianReal 0 1) (Z n ω)}) atTop (𝓝 0) := by
  have habs (n : ℕ) (ω : Ω n) :
      |kernelCdfDistance (condDistrib (X n) (Z n) (μ n)) (gaussianReal 0 1) (Z n ω)| =
        kernelCdfDistance (condDistrib (X n) (Z n) (μ n)) (gaussianReal 0 1) (Z n ω) := by
    apply abs_of_nonneg
    rw [kernelCdfDistance_eq_rational]
    exact (rationalKernelCdfDistance_mem_unitInterval _ _ _).1
  constructor
  · intro h ε hε
    simpa only [habs] using h.distance_tendsto_zero.tails ε hε
  · intro h
    refine ⟨hX, hZ, ⟨?_, ?_⟩⟩
    · intro n
      exact (measurable_conditional_gaussian_distance (μ n) (X n) (Z n) (hZ n)).aemeasurable
    · intro ε hε
      simpa only [habs] using h ε hε

/-- A constant kernel equal to the reference law has exactly zero CDF distance.
For probability reference laws this is a concrete witness for the distance interface. -/
theorem kernelCdfDistance_const_self {S : Type*} [MeasurableSpace S]
    (ν : Measure ℝ) (s : S) : kernelCdfDistance (Kernel.const S ν) ν s = 0 := by
  simp [kernelCdfDistance]

end ELU
