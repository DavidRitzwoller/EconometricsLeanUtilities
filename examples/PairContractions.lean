import ELU.Algebra.FiniteSums.PairContractions
import Mathlib.Tactic.Ring

open ELU Finset

-- Only the diagonal is in the support. Four possible shared ends
-- contribute a linear bound even though the sum has four free indices.
example {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i, (∑ j, |w i j|) ≤ 1) (hsym : ∀ i j, w i j = w j i)
    (f : Fin n → Fin n → Fin n → Fin n → ℝ) (hf : ∀ i j k l, |f i j k l| ≤ 1)
    (hz : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → f i j k l = 0) :
    |∑ i, ∑ j, ∑ k, ∑ l, w i j * w k l * f i j k l| ≤ 4 * n := by
  let a (i j : Fin n) : ℝ := if i = j then 1 else 0
  have hs (i : Fin n) : #{k | k ≠ i ∧ a i k ≠ 0} ≤ 0 := by
    simp [a, eq_comm (a := i)]
  have he := dependent_quad_sum a w f hs hw hsym hf (by simpa [a] using hz)
  simpa using he

-- The two cross pairings have quadratic total weight.
example {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i, (∑ j, |w i j|) ≤ 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, |w i k * w j l + w i l * w j k|) ≤ 2 * (n : ℝ) ^ 2 := by
  simpa [crossPair] using crossPair_total w hw
