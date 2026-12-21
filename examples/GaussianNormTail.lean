import ELU.Probability.Gaussian.Concentration.GaussianNormTail
import ELU.Probability.Gaussian.Concentration.GaussianCoordinateTail
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open ELU MeasureTheory ProbabilityTheory Real Matrix

namespace SingularColumn

noncomputable abbrev P := gaussianReal 0 1

def A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

def X (z : ℝ) (_ : Fin 1) (_ : Fin 2) := z

theorem symmetric : A.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [A]

theorem model : GaussianArray P X A 1 := by
  let L : ℝ →L[ℝ] (Fin 1 → Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  refine ⟨(IsGaussian.hasGaussianLaw_id (μ := P)).map L, fun _ _ ↦ integral_id_gaussianReal,
    ?_⟩
  intro j l i k
  rw [Subsingleton.elim j l]
  change cov[id, id; P] = _
  rw [covariance_self measurable_id.aemeasurable, Matrix.one_apply_eq, mul_one]
  simp [P, variance_id_gaussianReal, A]

-- The two rows are identical and the covariance has one zero eigenvalue.
example : P.real {z | 2 * z ^ 2 ≤ 1} ≤ exp (-(1 / 16)) := by
  have he : ∀ i, symmetric.eigenvalues i ≤ 2 := by
    intro i
    refine (eigenvalue_bounds (c := 0) (C := 2) symmetric ?_ ?_ i).2
    · intro x
      simp [A, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1)]
    · intro x
      simp [A, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - x 1)]
  have ht := model.norm_lower_tail symmetric 0 (by simp) (by norm_num) he
  norm_num [Fin.sum_univ_two, A, X, ← two_mul] at ht
  exact ht

example : P.real {z | 3 ≤ |z|} ≤ 2 * exp (-(9 / 2)) := by
  have hv : Var[id; P] ≤ 1 := by simp [P, variance_id_gaussianReal]
  have ht := gaussian_abs_tail (IsGaussian.hasGaussianLaw_id (μ := P))
    integral_id_gaussianReal zero_lt_one hv (by norm_num : (0 : ℝ) ≤ 3)
  norm_num at ht
  exact ht

end SingularColumn
