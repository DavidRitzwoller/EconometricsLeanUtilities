/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthogonal rotation of the columns of a Gaussian array

Rotating into the eigenbasis of the column factor preserves every row
inner product. In that basis distinct columns have zero cross-covariance
and are independent. Positive eigenvalues permit a common normalization.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]

/-- Orthogonal mixing of columns preserves every row inner product. -/
theorem gram_mixCols (U : Matrix J J ℝ) (hu : Uᵀ * U = 1) (x : J → I → ℝ) (i k : I) :
    ∑ j, mixCols U x j i * mixCols U x j k = ∑ j, x j i * x j k := by
  let M : Matrix J I ℝ := Matrix.of x
  have he : (U * M)ᵀ * (U * M) = Mᵀ * M := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᵀ, hu, Matrix.mul_one]
  exact congrArg (fun N : Matrix I I ℝ ↦ N i k) he

/-- A real symmetric matrix is diagonal in its orthonormal eigenbasis. -/
theorem exists_orthogonal_diagonalization {B : Matrix J J ℝ} (h : B.IsHermitian) :
    ∃ U : Matrix J J ℝ, Uᵀ * U = 1 ∧ U * B * Uᵀ = diagonal h.eigenvalues := by
  let V : Matrix J J ℝ := h.eigenvectorUnitary
  refine ⟨Vᵀ, ?_, ?_⟩
  · rw [transpose_transpose, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  · rw [transpose_transpose, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    simpa [V, Function.comp_def] using he

variable [Finite I] {μ : Measure Ω} {X : Ω → J → I → ℝ}
    {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- The rotated columns are independent, including those with eigenvalue zero. -/
theorem GaussianArray.rotate (h : GaussianArray μ X A B) (hb : B.IsHermitian) :
    ∃ Y : Ω → J → I → ℝ, GaussianArray μ Y A (diagonal hb.eigenvalues) ∧
      iIndepFun (fun j ω ↦ Y ω j) μ ∧
      ∀ ω i k, ∑ j, X ω j i * X ω j k = ∑ j, Y ω j i * Y ω j k := by
  obtain ⟨U, hu, hd⟩ := exists_orthogonal_diagonalization hb
  have hg := h.cols U
  rw [hd] at hg
  exact ⟨_, hg, hg.indep_of_diagonal, fun ω i k ↦ (gram_mixCols U hu (X ω) i k).symm⟩

/-- With a positive definite column factor the same sample space carries
independent Gaussian vectors with common covariance and a simultaneous
weighted representation of all row inner products. -/
theorem GaussianArray.weighted_gram (h : GaussianArray μ X A B) (hb : B.PosDef) :
    ∃ G : Ω → J → I → ℝ, GaussianArray μ G A (1 : Matrix J J ℝ) ∧
      iIndepFun (fun j ω ↦ G ω j) μ ∧
      ∀ ω i k, ∑ j, X ω j i * X ω j k =
        ∑ j, hb.1.eigenvalues j * (G ω j i * G ω j k) := by
  obtain ⟨Y, hy, _, he⟩ := h.rotate hb.1
  let v := hb.1.eigenvalues
  let d := fun j ↦ (Real.sqrt (v j))⁻¹
  have hd (j : J) : d j * v j * d j = 1 := by
    have hs : 0 < Real.sqrt (v j) := Real.sqrt_pos_of_pos (hb.eigenvalues_pos j)
    unfold d
    field_simp
    exact (Real.sq_sqrt (hb.eigenvalues_pos j).le).symm
  have hg := hy.cols (diagonal d)
  rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
    show (fun j ↦ d j * hb.1.eigenvalues j * d j) = (fun _ ↦ 1) from funext hd] at hg
  refine ⟨_, ?_, hg.indep_of_diagonal, ?_⟩
  · simpa only [diagonal_one] using hg
  · intro ω i k
    rw [he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mixCols, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    calc
      _ = (d j * v j * d j) * (Y ω j i * Y ω j k) := by rw [hd, one_mul]
      _ = _ := by unfold v; ring

end ELU
