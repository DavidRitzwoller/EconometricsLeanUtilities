import ELU.Probability.Gaussian.Arrays.GaussianVector
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory ELU Matrix

-- Two independent coordinates sum to a centered Gaussian of variance two.
example :
    (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)).map (fun x ↦ x 0 + x 1) =
      gaussianReal 0 2 := by
  have h := (gaussianVector_pi (Fin 2)).linear_map (fun _ ↦ 1)
  simpa [dotProduct, Fin.sum_univ_two, one_add_one_eq_two] using h

-- Permuting the two input coordinates preserves their joint law.
example :
    let μ := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    IdentDistrib (fun x ↦ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) id μ μ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have he : L * 1 * Lᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have h := (gaussianVector_pi (Fin 2)).mulVec L
  rw [he] at h
  exact h.identDistrib (gaussianVector_pi (Fin 2))
