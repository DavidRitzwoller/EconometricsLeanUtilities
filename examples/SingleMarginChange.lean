import ELU.Probability.Gaussian.Perturbation.PairedArrays.SingleMarginChange
import Mathlib.Tactic.Linarith

open ELU Matrix Real MeasureTheory

-- At fixed unit variances, moving only within-block correlations leaves
-- a second order error with the squared cross entry as a factor.
example {d : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℝ} (w : Fin d → ℝ) (δ : ℝ)
    (i j : Fin 2) {x b : ℝ} (hx : |x| ≤ 1 / 4)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ha' : ∀ k, A k k = 1) (hb' : ∀ k, B k k = 1)
    (hz : 0 ≤ b) (hs : b ≤ 3 / 16)
    (hu : ∀ k l, |A k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b)
    (hv : ∀ k l, |B k l - (1 : Matrix (Fin 2) (Fin 2) ℝ) k l| ≤ b) :
    let R := Matrix.single i j x
    let E := weightedGramEvent (I := Fin 2) w δ 0 1
    |pairedEventCov A B R E E - pairedEventCov 1 1 R E E| ≤
      marginalRemainderConstant (3 / 4 - 1 / 2) * x ^ 2 * noiseSize d 2 (b / (1 / 2)) 1 ^ 2 := by
  intro R E
  have hm : MeasurableSet E := measurableSet_weightedGramEvent _ _ _ _
  have he : RowSignInvariant E := rowSignInvariant_weightedGramEvent _ _ _ _
  have hp (C : Matrix (Fin 2) (Fin 2) ℝ) : (centeredArrayLaw (Fin d) C).real E ≤ 1 := by
    have := centeredArrayLaw_probability (Fin d) C
    exact measureReal_le_one
  have ht := single_margin_expansion i j (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 3 / 4) (by linarith : 3 / 4 ≤ 1 - |x|)
    hm hm he he ha hb hz hu hv (by linarith) (le_refl 1)
    (exp_le_one_iff.mpr (by norm_num)) (hp _) (hp _) (hp _) (hp _)
  simpa [singleCrossScore, ha', hb'] using ht
