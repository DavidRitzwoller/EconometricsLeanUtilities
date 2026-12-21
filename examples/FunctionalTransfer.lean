import ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalTransfer
import Mathlib.Tactic.Ring

open ELU MeasureTheory ProbabilityTheory Matrix

-- If both couplings have norm at most one half, changing the cross
-- matrix by e changes this covariance by at most twice e.
example {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [MeasurableSpace Ω] {μ : Measure Ω} {X X' : Ω → I → ℝ} {Y Y' : Ω → J → ℝ}
    {S T : Matrix I J ℝ} {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {e : ℝ}
    (h : StandardCoupling μ X Y S) (h' : StandardCoupling μ X' Y' T)
    (hf : SecondBound (whiteGaussian I) f 1) (hg : SecondBound (whiteGaussian J) g 1)
    (hg' : ∀ y, g (-y) = g y) (hs : EuclideanBound S (1/2)) (ht : EuclideanBound T (1/2))
    (he : 0 ≤ e) (hd : EuclideanBound (S - T) e) :
    |cov[fun z ↦ f (X z), fun z ↦ g (Y z); μ] - cov[fun z ↦ f (X' z), fun z ↦ g (Y' z); μ]| ≤
      2 * e := by
  refine (h.functional_change_right h' hf hg hg' (by norm_num) (by norm_num)
    hs ht (by norm_num) hs ht he hd).trans_eq ?_
  ring
