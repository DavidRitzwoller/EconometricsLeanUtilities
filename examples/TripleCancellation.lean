import ELU.Algebra.FiniteSums.TripleCancellation
import Mathlib.Tactic.Ring

open ELU Finset

-- Removing the diagonals from a centered four-factor sum costs order
-- n squared even with unrestricted weights on the repeated index.
example {I : Type*} [Fintype I] [DecidableEq I] (x w : I → ℝ)
    (hx : ∑ i, x i = 0) (hm : ∀ i, |x i| ≤ 1) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      (x i * x j) * (x i * x k) * w i else 0| ≤ 6 * (Fintype.card I : ℝ) ^ 2 := by
  let a (i j : I) : ℝ := if i = j then 1 else 0
  let g (i j k : I) := (x i * x j) * (x i * x k) * w i
  have hs (i : I) : #{j | j ≠ i ∧ a i j ≠ 0} ≤ 0 := by simp [a,eq_comm]
  have hg (i j k : I) : |g i j k| ≤ 1 := by
    have h (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
    exact h _ _ (h _ _ (h _ _ (hm i) (hm j)) (h _ _ (hm i) (hm k))) (hw i)
  have hz : ∑ i, ∑ j, ∑ k, g i j k = 0 := by
    simpa only [g, add_zero] using sum_centered_triple x w (fun _ ↦ 0) (fun _ ↦ 0) hx
  have ht := sparse_triple_cancellation a g g hs (by simp [a]) zero_le_one zero_le_one
    (le_refl 0) hg hg hz (by simp)
  exact ht.trans_eq (by rw [Nat.cast_zero]; ring)
