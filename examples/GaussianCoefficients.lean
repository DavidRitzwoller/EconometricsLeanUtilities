import ELU.Probability.Gaussian.Chaos.GaussianCoefficients
import ELU.Probability.Gaussian.Chaos.StandardCoupling

open ELU Real MeasureTheory Matrix
open scoped RealInnerProductSpace

-- Opposite exponential tilts in two coordinates.
example : ⟪wickVector ![1, 2], wickVector ![-1, -2]⟫ = exp (-5) := by
  rw [wickVector_inner]
  norm_num [dotProduct, Fin.sum_univ_two]

-- A symmetrized tilt has no odd coefficient, in every finite dimension.
example {I : Type*} [Fintype I] (t : I → ℝ) (m : ℕ) (hm : Odd m) :
    gaussianCoeff I m (wickVector t + wickVector (-t)) = 0 := by
  apply gaussianCoeff_odd _ hm
  rw [map_add, whiteReflection_wick, whiteReflection_wick, neg_neg, add_comm]

-- Every degree contributes to the second moment of a real tilt.
example {I : Type*} [Fintype I] (t : I → ℝ) :
    HasSum (fun m ↦ ‖gaussianCoeff I m (wickVector t)‖ ^ 2) (exp (t ⬝ᵥ t)) := by
  rw [← wickVector_inner, real_inner_self_eq_norm_sq]
  exact gaussianCoeff_parseval _
