import ELU.Algebra.TensorProducts.TensorTransfer

open ELU Matrix

-- Two inputs enter one output as their arithmetic mean.
-- The degree-m norm bound decays as 2^(-m/2).
example (m : ℕ) (x : WordSpace (Fin 2) m) :
    ‖tensorPowerMap (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℝ) m x‖ ≤
      Real.sqrt (1 / 2) ^ m * ‖x‖ := by
  apply tensorPowerMap_le _ (by positivity)
  apply euclideanBound_of_sum_sq
  rw [Real.sq_sqrt (by norm_num)]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one]
