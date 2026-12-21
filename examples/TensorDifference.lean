import ELU.Algebra.TensorProducts.TensorDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open ELU Matrix

-- Above degree one, transferring through two contractions of size
-- at most one half costs at most twice the size of their difference.
example {I J : Type*} [Fintype I] [Fintype J] {S T : Matrix I J ℝ}
    (hs : EuclideanBound S (1 / 2)) (ht : EuclideanBound T (1 / 2))
    {e : ℝ} (he : 0 ≤ e) (hc : EuclideanBound (S - T) e)
    {x : TensorSeries J} (hx : ∀ m < 2, x m = 0) :
    ‖tensorTransfer S (hs.mono (by norm_num) (by norm_num)) x -
      tensorTransfer T (ht.mono (by norm_num) (by norm_num)) x‖ ≤ 2 * e * ‖x‖ := by
  refine (tensorTransfer_change _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    hs ht (by norm_num) hs ht he hc hx).trans_eq ?_
  ring
