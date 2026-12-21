import ELU.Statistics.Regression.ResidualProjection
import Mathlib.Tactic.NormNum

open ELU

-- In a sample of size three, two coordinates away from index zero
-- differ. The squared length of the first projection row is
-- positive, and subtracting an arbitrary slope preserves the residual.
example (y : Fin 3 → ℝ) (b : ℝ) :
    let w := fun i : Fin 3 ↦ (i.val : ℝ)
    0 < ∑ k, residualWeight (center w) 0 k ^ 2 ∧
    residualize y w 0 =
      ∑ k, residualWeight (center w) 0 k * (center y k - b * center w k) := by
  intro w
  have he : center w 1 ≠ center w 2 := by
    simp only [center, ne_eq, sub_left_inj]
    norm_num [w, Fin.val_one, Fin.val_two]
  have hw : center w ≠ 0 := fun h ↦ he (by rw [h]; rfl)
  exact ⟨sum_sq_pos_of_ne_zero (residualWeight_ne_zero _ 0 1 2 (by decide) (by decide) he),
    residualize_eq_project_sub _ _ _ (sum_sq_pos_of_ne_zero hw) _⟩
