import ELU.Probability.Gaussian.Arrays.ConstantComparison

open ELU MeasureTheory Matrix

-- A unit-variance common mean on n rows adds the all-ones
-- covariance even when the baseline covariance is singular.
example {D : Type*} [Fintype D] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    (∫ m, (shiftedArrayLaw A m).real E ∂meanPrior D n n) =
      (centeredArrayLaw D (A + Matrix.of fun _ _ ↦ 1)).real E := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [shiftedArrayLaw_integrated h hn.le he]
  have hm : (n : ℝ) • meanProjection n = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, meanProjection, Matrix.of_apply, Matrix.of_apply]
    field_simp
  rw [hm]
