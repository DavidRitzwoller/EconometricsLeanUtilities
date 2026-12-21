import ELU.Probability.Gaussian.Likelihood.VarianceInflation

open ELU MeasureTheory Real

-- The two variances grow with the number of copies. Their
-- difference is fixed, while the event bound tends to zero.
example {m : ℕ} [NeZero m] {A : Set (Fin m → ℝ)} (ha : MeasurableSet A) :
    |(diagonalNormal (fun _ : Fin m ↦ (m : ℝ) ^ 2 + 2)).real A -
      (diagonalNormal (fun _ : Fin m ↦ (m : ℝ) ^ 2)).real A| ≤
        √(1 / (m : ℝ) ^ 3) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : ((m : ℝ) ^ 2 + 2) / m ^ 2 - 1 ≤ 2 / (Fintype.card (Fin m) : ℝ) ^ 2 := by
    rw [Fintype.card_fin, add_div, div_self (by positivity), add_comm, add_sub_cancel_right]
  simpa using diffuse_variance_event (by positivity) (by linarith) ht ha
