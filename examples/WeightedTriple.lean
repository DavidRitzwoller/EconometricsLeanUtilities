import ELU.Probability.SharedTriple

open ELU Matrix Finset

-- Restrict a centered weighted sum to distinct indices. Use total
-- absolute row mass even when the covariance has no sparse support.
example {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) {D : ℝ}
    (hs : ∀ i, ∑ j, |A i j| ≤ D) (hd : ∀ i, A i i = 1)
    (x a : I → ℝ) (hx : ∑ i, x i = 0) (f : I → I → I → ℝ)
    (ha : ∀ i j k, |(x i * x j) * (x i * x k) * a i| ≤ 1)
    (he : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      |f i j k - (x i * x j) * (x i * x k) * a i| ≤ tripleMass A i j k) :
    |∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0| ≤
      3 * (Fintype.card I : ℝ) ^ 2 * D := by
  let g := fun i j k ↦ (x i * x j) * (x i * x k) * a i
  have hz : ∑ i, ∑ j, ∑ k, g i j k = 0 := by
    simpa [g] using sum_centered_triple x a (fun _ ↦ 0) (fun _ ↦ 0) hx
  simpa using weighted_triple_cancellation A f g hs hd zero_le_one (le_refl 0) ha hz
    (by simpa [g] using he)
