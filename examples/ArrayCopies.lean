import ELU.Algebra.Matrices.ArrayCopies

open ELU Matrix Finset

-- Subtract a separate intercept in each copy before pooling.
example {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (z : D × Fin n → ℝ) (w : D → ℝ) :
    ∑ p : D × Fin n, w p.1 * (arrayCopies D (centeringMatrix n) *ᵥ z) p = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, arrayCopies_center_sum, mul_zero, sum_const_zero]
