import ELU.Algebra.Projections.ResidualComplement
import ELU.Algebra.Projections.AbsoluteRowBound

open ELU Matrix

-- A two-direction projection applied to a correlation matrix of
-- bounded absolute row sums has dimension-free squared error.
example {n : ℕ} {x : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {R : ℝ}
    (hn : 0 < n) (hx : ∑ i, x i = 0) (hv : 0 < ∑ i, x i ^ 2)
    (ha : A.PosSemidef) (hr : 0 ≤ R) (hu : ∀ i, ∑ j, |A i j| ≤ R) :
    (∑ i, ∑ j, (residualComplement x * A) i j ^ 2) ≤ 2 * R ^ 2 := by
  have hb := euclideanBound_of_psd_row_sum ha hr hu
  have ht : Aᵀ = A := by ext i j; simpa using ha.1.apply i j
  rw [mul_comm, ← residualComplement_sum_sq hn hx hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_row_sq_eq_congruence _ ht, sq R]
  exact (hb.mul hb).congruence_row (mul_nonneg hr hr) _ _
