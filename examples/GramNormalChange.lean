import ELU.Probability.Gaussian.GramMatrices.Comparison.GramNormalChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ELU Real Finset

-- A comparison of two weighted sums of squares. Both underlying
-- pair covariance matrices are singular.
example {d : ℕ} {w : Fin d → ℝ} (hw : 0 < ∑ j, w j ^ 2) (δ : ℝ) {r : ℝ}
    (hr : |r| ≤ 1 / 2) :
    |gramNormalTail w δ 1 1 1 - gramNormalTail w δ (1+r) (1+r) (1+r)| ≤
      36 * √d * |r| := by
  have hx : 1 / 2 ≤ 1 + r := by linarith [(abs_le.mp hr).1]
  have hy : 1 + r ≤ 2 := by linarith [(abs_le.mp hr).2]
  have hz : |1 + r| ≤ 2 := by rw [abs_of_pos (by linarith)]; exact hy
  have he : |1 - (1 + r)| ≤ |r| := by simp
  exact gramNormalTail_change hw (by norm_num) (by norm_num) hx hx
    (by norm_num) hy (by norm_num) hz he he he δ
