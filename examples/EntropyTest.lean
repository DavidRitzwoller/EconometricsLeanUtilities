import ELU.Probability.Distributions.EntropyTest
import Mathlib.Tactic.Linarith

open ELU MeasureTheory ProbabilityTheory Real

-- A centered unit sub-Gaussian test of mean one under the second law
-- requires at least half a unit of divergence.
example {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure ν]
    {X L : Ω → ℝ} (hl : Measurable L) (hi : Integrable L ν)
    (he : ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (exp (L ω))))
    (hx : Integrable X ν) (hs : HasSubgaussianMGF X 1 μ) (hm : ν[X] = 1) :
    1 / 2 ≤ ν[L] := by
  have ht := subgaussian_entropy_test hl hi he hx hs 1
  rw [hm] at ht
  norm_num at ht
  linarith
