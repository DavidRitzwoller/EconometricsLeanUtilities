import ELU.Analysis.Differentiation.PowerMomentDerivative
import ELU.Analysis.Differentiation.QuadraticDerivative
import Mathlib.Tactic.NormNum

open ELU Matrix MeasureTheory

-- Change the coefficient of a variable in its own fourth moment.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (h : AllMoments μ X) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω, (X ω + t * X ω) ^ 4 ∂μ)
      (4 * ∫ ω, X ω ^ 4 ∂μ) 0 := by
  have hd := hasDerivAt_power_moment h h (allMoments_const 1) 3
  norm_num [← pow_succ'] at hd
  exact hd

example (v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (v + t • Pi.single 1 1) ⬝ᵥ (v + t • Pi.single 1 1))
      (2 * v 1) 0 := by
  simpa using hasDerivAt_quadratic_coordinate (transpose_one (n := Fin 3) (α := ℝ)) v 1
