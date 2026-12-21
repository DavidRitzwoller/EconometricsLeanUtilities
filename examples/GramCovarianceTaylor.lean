import ELU.Probability.Gaussian.GramMatrices.Comparison.GramCovarianceTaylor
import Mathlib.Tactic.Linarith

open ELU Real Matrix

-- When only correlations change, two absolute Gram thresholds on
-- overlapping pairs have zero first derivative at independence.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (hh : H.IsHermitian) (hz : ∀ i, H i i = 0) :
    HasDerivAt (fun t : ℝ ↦ weightedGramCov w δ (1 + t • H) 0 1 0 2) 0 0 := by
  have h := hasDerivAt_arrayCov (rowSignInvariant_weightedGramEvent w δ 0 1)
    (rowSignInvariant_weightedGramEvent w δ 0 2) (measurableSet_weightedGramEvent _ _ _ _)
    (measurableSet_weightedGramEvent _ _ _ _) hh
  simpa only [hz, zero_mul, Finset.sum_const_zero, weightedGramCov] using h

-- The same variation has a second-order finite bound.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (ha : A.IsHermitian) (hz : ∀ i, A i i = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hp : ∀ i j, |A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ r) :
    |weightedGramCov w δ A 0 1 0 2 -
      weightedGramCov w δ 1 (0 : Fin 3) 1 0 2| ≤
      374 * (4 * (3 * r)) ^ 2 * quadraticLevel (d * 3) 1 ^ 2 := by
  have h := weightedGramCov_remainder (w := w) (δ := δ) 0 2 (i := (0 : Fin 3)) (j := 1)
    (by decide) ha hr
    (by rw [Fintype.card_fin]; norm_num; linarith) hp (le_refl 1)
    (exp_le_one_iff.mpr (by norm_num)) (fun u v c _ _ _ ↦ (gaussianGramTail_range w δ _ _).2)
  simpa only [hz, sub_self, zero_mul, Finset.sum_const_zero, sub_zero, Fintype.card_fin,
    Nat.cast_ofNat, mul_one] using h
