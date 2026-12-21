import ELU.Probability.Gaussian.Perturbation.PairedArrays.SignedEventChange

open ELU MeasureTheory Matrix Finset

-- The second margin is a two-sided exceedance of one coordinate.
-- A bound on both event probabilities factors out of the signed sum.
example {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Fintype K] [DecidableEq K]
    {U V : K → Matrix I J ℝ} {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}
    {b c : K → ℝ} {r e p : ℝ} {E : Set (I → ℝ)} (j : J) (t : ℝ)
    (h : SignedComponents σ S T U V r e b c)
    (hS : ∀ i, EuclideanBound (S i) 1) (hT : ∀ i, EuclideanBound (T i) 1)
    (hU : ∀ k, EuclideanBound (U k) 1) (hV : ∀ k, EuclideanBound (V k) 1)
    (hm : MeasurableSet E) (ha : (whiteGaussian I).real E ≤ p)
    (hb : (whiteGaussian J).real {y | t ≤ |y j|} ≤ p) :
    ∃ hn : MeasurableSet {y : J → ℝ | t ≤ |y j|},
    |∑ i, (eventTransfer hm hn (hS i) - eventTransfer hm hn (hT i) -
      ∑ k, (eventTransfer hm hn (hU k) - eventTransfer hm hn (hV k)))| ≤
      signedChangeCost H r e b c * p := by
  have hn : MeasurableSet {y : J → ℝ | t ≤ |y j|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply j))
  exact ⟨hn, h.events hS hT hU hV hm hn (by intro y; simp) ha hb⟩
