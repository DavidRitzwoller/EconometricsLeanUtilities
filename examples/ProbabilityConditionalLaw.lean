module

import ELU.Probability.ConditionalLaw

/-!
# Usage diagnostics for conditional CDF distance

The full real supremum has measurable tail events and the same bounds as its
rational representation. The second example uses one exceptional null set to
rewrite the full distance as a supremum of conditional event expectations.
-/

open MeasureTheory ProbabilityTheory Set ELU
open scoped MeasureTheory ProbabilityTheory

-- The real-threshold distance gives measurable, bounded random variables.
example {S : Type*} [MeasurableSpace S]
    (κ : Kernel S ℝ) [IsMarkovKernel κ] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (ε : ℝ) :
    MeasurableSet {s | ε ≤ kernelCdfDistance κ ν s} ∧
      ∀ s, 0 ≤ kernelCdfDistance κ ν s ∧ kernelCdfDistance κ ν s ≤ 1 := by
  constructor
  · exact measurableSet_le measurable_const (measurable_kernelCdfDistance κ ν)
  · intro s
    rw [kernelCdfDistance_eq_rational]
    exact rationalKernelCdfDistance_mem_unitInterval κ ν s

-- Countability permits all event-expectation equalities on one common null set.
example {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (Z : Ω → S) (hY : Measurable Y) (hZ : Measurable Z) :
    ∀ᵐ ω ∂μ, kernelCdfDistance (condDistrib Y Z μ) (gaussianReal 0 1) (Z ω) =
      ⨆ q : ℚ, |(μ⟦Y ⁻¹' Iic (q : ℝ) | MeasurableSpace.comap Z inferInstance⟧) ω -
        cdf (gaussianReal 0 1) (q : ℝ)| := by
  filter_upwards [conditional_cdf_ae_eq_all_rat μ Y Z hY hZ] with ω hω
  rw [kernelCdfDistance_eq_rational, rationalKernelCdfDistance]
  exact iSup_congr fun q ↦ congrArg (fun t : ℝ ↦ |t - cdf (gaussianReal 0 1) (q : ℝ)|)
    (hω q)
