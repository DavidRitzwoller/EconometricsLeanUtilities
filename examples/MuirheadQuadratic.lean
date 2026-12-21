import ELU.Literature.MuirheadQuadratic.Theorem
import Mathlib.Tactic.Ring

open ELU MeasureTheory ProbabilityTheory Matrix

example (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] :
    GaussianQuadraticTransform Ω I := muirhead_quadraticTransform Ω I

-- A rank-one image of a standard Gaussian vector. The two rows coincide.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (ha : A.IsHermitian) :
    (∫ z, Complex.exp (Complex.I * (quadraticValue A (fun _ ↦ z (0 : Fin 2)) : ℂ))
      ∂Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)) ^ 2 *
        quadraticDet (Matrix.of fun _ _ ↦ 1) A = 1 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have h := (gaussianVector_pi (Fin 2)).mulVec L
  have hp := (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).mul_mul_conjTranspose_same L
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  have he : L * 1 * Lᵀ = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext i j
    simp [L, Matrix.mul_apply]
  have hv (z : Fin 2 → ℝ) : L *ᵥ z = fun _ ↦ z 0 := by
    ext i
    simp [L, mulVec, dotProduct]
  simpa only [he, id_eq, hv] using muirhead_quadraticTransform _ _ h hp ha
