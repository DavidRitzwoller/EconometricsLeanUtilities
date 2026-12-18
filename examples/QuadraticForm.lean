module

import ELU.Probability.QuadraticForm
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory

-- The two ordered off-diagonal entries give 2 X₀ X₁, of variance 4 v².
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin 2 → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    (v : ℝ) (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v) :
    variance (fun ω ↦ quadraticValue (fun i j ↦ if i = j then 0 else 1)
      (fun i ↦ X i ω)) μ = 4 * v ^ 2 := by
  have h := (quadraticValue_moments hm hi hz h4 hv
    (fun i j ↦ if i = j then 0 else 1) (by intro i j; simp [eq_comm])).2.2
  rw [h]
  norm_num [Fin.sum_univ_two]
  ring
