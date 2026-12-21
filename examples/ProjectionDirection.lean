import ELU.Algebra.Projections.ProjectionDirection
import Mathlib.Tactic.Ring

open ELU Matrix MeasureTheory ProbabilityTheory

-- Reflection with normal (1,-1) exchanges the two coordinates.
example :
    let μ := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    IdentDistrib (fun x ↦ ![unitDirection x 1, unitDirection x 0]) unitDirection μ μ := by
  have ht : 0 < ∑ i, (1 : Matrix (Fin 2) (Fin 2) ℝ) i i := by simp
  have h := ((gaussianVector_pi (Fin 2)).direction transpose_one (one_mul _) ht).reflect ![1,-1]
  rw [one_mulVec] at h
  have he (y : Fin 2 → ℝ) : reflectionMatrix ![1,-1] *ᵥ y = ![y 1, y 0] := by
    rw [reflectionMatrix_mulVec]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [dotProduct, Fin.sum_univ_two]
      ring
    · have : j = 0 := Subsingleton.elim _ _
      simp [this, dotProduct, Fin.sum_univ_two]
      ring
  simp only [id_eq, he] at h
  exact h
