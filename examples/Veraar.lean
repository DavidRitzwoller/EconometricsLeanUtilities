import ELU.Literature.Veraar.Theorem

open ELU MeasureTheory
open scoped RealInnerProductSpace

example (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] : EvenGaussianContraction Ω I J :=
  even_gaussian_contraction Ω I J

-- A symmetrized tilt tested against an ordinary tilt. Only the first
-- function is required to be even.
example {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {μ : Measure Ω}
    {X : Ω → I → ℝ} {Y : Ω → J → ℝ} {S : Matrix I J ℝ}
    (h : StandardCoupling μ X Y S) (u : I → ℝ) (v : J → ℝ)
    (hb : EuclideanBound S (1 / 2)) :
    let f := wickVector u + wickVector (-u) - (wickVector 0 + wickVector 0)
    let g := wickVector v - wickVector 0
    |⟪gaussianPullback h.fst f, gaussianPullback h.snd g⟫| ≤ (1 / 4) * ‖f‖ * ‖g‖ := by
  intro f g
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  apply even_gaussian_contraction Ω I J h f g _ _ _ _ (by norm_num) hb
  · simp only [f, inner_sub_right, inner_add_right, wickVector_inner, zero_dotProduct, sub_self]
  · simp only [g, inner_sub_right, wickVector_inner, zero_dotProduct, sub_self]
  · left
    simp only [f, map_sub, map_add, whiteReflection_wick, neg_neg, neg_zero]
    rw [add_comm (wickVector (-u))]
