module

import ELU.Probability.ConditionalApproximation
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Usage diagnostics for the conditional Gaussian target

A constant Gaussian kernel supplies a concrete zero-distance example on
varying finite latent spaces. This is an example of the distance interface,
not a claim about the conditional law of the paper's estimator. The subsequent
examples assume convergence and demonstrate how to use the target predicate;
they do not establish a Gaussian approximation theorem.
-/

open MeasureTheory ProbabilityTheory Filter ELU
open scoped Topology

section VaryingFiniteSpaces

local instance (n : ℕ) : MeasurableSpace (Fin (n + 1)) := ⊤

-- Each carrier is nonempty and carries an explicit probability measure.
example : ArrayTendstoInProbabilityZero
    (fun n ↦ Measure.dirac (0 : Fin (n + 1)))
    (fun n s ↦ kernelCdfDistance (Kernel.const (Fin (n + 1)) (gaussianReal 0 1))
      (gaussianReal 0 1) s) := by
  simpa only [kernelCdfDistance_const_self] using
    array_tendsto_zero_zero (fun n ↦ Measure.dirac (0 : Fin (n + 1)))

end VaryingFiniteSpaces

-- Convergence of the rational representation suffices for the full target.
example {Ω L : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (L n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ) (Z : (n : ℕ) → Ω n → L n)
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n))
    (h : ArrayTendstoInProbabilityZero μ
      (fun n ω ↦ rationalKernelCdfDistance (condDistrib (X n) (Z n) (μ n))
        (gaussianReal 0 1) (Z n ω))) :
    ArrayConditionalGaussianApproximation μ X Z := by
  refine ⟨hX, hZ, ?_⟩
  simpa only [kernelCdfDistance_eq_rational] using h

-- A supplied target hypothesis gives the ordinary tail-event formulation.
example {Ω L : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (L n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → ℝ) (Z : (n : ℕ) → Ω n → L n)
    (h : ArrayConditionalGaussianApproximation μ X Z) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {ω | ε ≤ kernelCdfDistance
      (condDistrib (X n) (Z n) (μ n)) (gaussianReal 0 1) (Z n ω)}) atTop (𝓝 0) :=
  (array_conditional_gaussian_iff_tails μ X Z h.measurable_statistic
    h.measurable_information).mp h ε hε
