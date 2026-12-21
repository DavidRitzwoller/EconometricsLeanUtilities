import ELU.Algebra.FiniteSums.ComplementCancellation
import ELU.Algebra.Centering

open ELU

-- A quadratic coordinate effect depends on the same data as the weights.
example {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, center x i * center x j * ((x i ^ 2 + x j ^ 2) / 2)) = 0 :=
  sum_centered_pair (sum_center x) (fun i ↦ x i ^ 2)
