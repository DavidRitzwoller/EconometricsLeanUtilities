import ELU.Algebra.Matrices.LayerCovariance

open ELU Matrix Finset

-- The two perturbations can coincide. Each has operator bound one.
example {I E : Type*} [Fintype I] [DecidableEq I] (A : E → Matrix I I ℝ)
    (hh : ∀ e, (A e).IsHermitian)
    (ha : ∀ e (x : I → ℝ), |x ⬝ᵥ (A e *ᵥ x)| ≤ ∑ i, x i ^ 2) (v : Fin 2 → E) :
    (layerCov A (1 / 16) (fun _ ↦ 1) v - (3 / 4 : ℝ) • (1 : Matrix I I ℝ)).PosSemidef := by
  exact (layerCov_lower A (1 / 16) (fun _ ↦ 1) v hh ha (by norm_num)
    (by simp)).sub_identity_psd (by norm_num)
