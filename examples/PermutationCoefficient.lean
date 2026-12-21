import ELU.Algebra.Permutations.PermutationCoefficient

open ELU Real

-- A single color. On the constant tensor the sum is independent of
-- the choice of permutation. The two embeddings can coincide.
example (n j : ℕ) :
    permutationCoeff (Function.Embedding.refl (Fin n × Unit)) (Function.Embedding.refl _) j
      (purePower (fun _ ↦ 1) (j + j)) = (n : ℝ) ^ j / j.factorial := by
  rw [permutationCoeff_pure]
  simp [permutationPair]

-- The norm bound for the same coefficient does not grow with n.
example (n j : ℕ) (x : WordSpace (Fin n × Unit) (j + j)) :
    |permutationCoeff (Function.Embedding.refl _) (Function.Embedding.refl _) j x| ≤
      (√8) ^ j * ‖x‖ := by
  simpa using permutationCoeff_bound (Function.Embedding.refl (Fin n × Unit))
    (Function.Embedding.refl _) j x
