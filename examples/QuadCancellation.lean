import ELU.Algebra.FiniteSums.QuadCancellation
import ELU.Algebra.Centering

open ELU Finset

-- An arbitrary cost on two indices drops out when a free index
-- carries a centered weight. All four sums retain repeated indices.
example {n : ℕ} (x : Fin n → ℝ) (cost : Fin n → Fin n → ℝ) :
    quadAverage (fun i j k l ↦ center x i * center x j * (center x k * center x l) *
      cost i k) = 0 := by
  simpa using quadAverage_free_right (sum_center x) 0 (fun i _ k ↦ cost i k)
