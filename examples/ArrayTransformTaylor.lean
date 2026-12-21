import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayTransformTaylor
import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticArrayLaw
import Mathlib.Tactic.Linarith

open ELU Matrix MeasureTheory ProbabilityTheory

-- Opposite covariance displacements cancel to first order, even if
-- the common reference point has a nontrivial kernel.
example {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {S H : Matrix I I ℝ} {A : J → Matrix I I ℝ} {p r K R w : ℝ}
    (h : ArrayScale A p R K) (hs : S.PosSemidef) (hr : 0 ≤ r)
    (hd : ∀ M, InCovBall S r M → TransformBound A M w)
    (h₁ : InCovBall S r (S + H)) (h₂ : InCovBall S r (S - H)) :
    ‖(arrayPhi A (S + H) - arrayPhi A S) + (arrayPhi A (S - H) - arrayPhi A S)‖ ≤
      4 * (Fintype.card J * K * r) ^ 2 * w := by
  have h1 := h.taylor hs hr hd (inCovBall_self hs hr) h₁ hr h₁.2
  have h2 := h.taylor hs hr hd (inCovBall_self hs hr) h₂ hr h₂.2
  rw [add_sub_cancel_left] at h1
  rw [sub_right_comm S H, sub_self, zero_sub, map_neg] at h2
  have he := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [sub_neg_eq_add, sub_add_add_cancel] at he
  exact he.trans_eq (by ring)

-- Reading the transform as an expectation on a Gaussian sample space.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {S : Matrix I I ℝ} {X : Ω → J → I → ℝ}
    (h : GaussianArray μ X S 1) (hs : S.PosSemidef) (A : J → Matrix I I ℝ)
    (ha : ∀ j, (A j).IsHermitian) :
    (∫ ω, Complex.exp (Complex.I * ((∑ j, quadraticValue (A j) (X ω j) : ℝ) : ℂ)) ∂μ) ^ 2 *
      (∏ j, quadraticDet S (A j)) = 1 := by
  rw [h.arrayPhi_eq hs, arrayPhi_sq hs ha]
