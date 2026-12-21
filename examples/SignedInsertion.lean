import ELU.Algebra.TensorProducts.SignedWordChange

open ELU Matrix Finset

-- Orthogonality removes the entire interaction of degree two.
-- Neither contraction bounds nor a choice of matrix dimensions is necessary.
example {I J K H : Type*} [Fintype H] [Fintype K] [DecidableEq K]
    {σ : H → K → ℝ} (hs : OrthogonalSigns σ) (U V : K → Matrix I J ℝ) :
    let S := fun h ↦ ∑ k, σ h k • U k
    let T := fun h ↦ ∑ k, σ h k • V k
    ∑ h, (wordPower (S h) 2 - wordPower (T h) 2 -
      ∑ k, (wordPower (U k) 2 - wordPower (V k) 2)) = 0 := by
  intro S T
  have hS (i) : S i = ∑ k, σ i k • U k := rfl
  have hT (i) : T i = ∑ k, σ i k • V k := rfl
  rw [hs.sum_insertion hS hT odd_one]
  exact sum_eq_zero fun i _ ↦ insertion_interaction_one (hS i) (hT i) _
