/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.GaussianQuadratic
public import ELU.Algebra.Projections.CenteredQuadratic
public import ELU.Probability.Gaussian.Arrays.GaussianRotation
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Spectral representation of centered Gaussian quadratic forms

Diagonalize the coefficient matrix after sandwiching it between
the two square roots of the covariance. No inverse is taken.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix MatrixOrder
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {A M : Matrix I I ℝ} {μ : Measure Ω} {X : Ω → I → ℝ}

theorem covariance_diagonalization [DecidableEq I] (hm : M.PosSemidef) (ha : A.IsHermitian) :
    ∃ (L : Matrix I I ℝ) (w : I → ℝ), L * Lᵀ = M ∧ Lᵀ * A * L = diagonal w ∧
      (A * M).trace = ∑ i, w i := by
  let S := CFC.sqrt M
  have hs : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have ht : Sᵀ = S := by simpa [IsHermitian] using hs.isHermitian
  have hq : (S * A * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hs.isHermitian.eq, ha.eq,
      Matrix.mul_assoc]
  obtain ⟨U,hu,he⟩ := exists_orthogonal_diagonalization hq
  let L := S * Uᵀ
  have hl : L * Lᵀ = M := by
    unfold L
    rw [transpose_mul, transpose_transpose, ht, ← Matrix.mul_assoc, Matrix.mul_assoc S, hu,
      Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self M hm.nonneg
  have hd : Lᵀ * A * L = diagonal hq.eigenvalues := by
    unfold L
    rw [transpose_mul, transpose_transpose, ht, ← he]
    simp only [Matrix.mul_assoc]
  refine ⟨L, _, hl, hd, ?_⟩
  rw [← hl, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hd, trace_diagonal]

theorem quadraticValue_mulVec (L A : Matrix I I ℝ) (z : I → ℝ) :
    quadraticValue A (L *ᵥ z) = quadraticValue (Lᵀ * A * L) z := by
  have he (B : Matrix I I ℝ) (x : I → ℝ) :
      quadraticValue B x = ∑ i, ∑ j, x i * B i j * x j := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  rw [he, he]
  simpa only [transpose_transpose] using (congruence_quadratic Lᵀ A z).symm

/-- The centered form is a weighted sum of independent centered chi-squares
with one degree of freedom. Negative weights are allowed. -/
theorem GaussianVector.quadratic_spectrum (h : GaussianVector μ X M) (hm : M.PosSemidef)
    (ha : A.IsHermitian) :
    ∃ w : I → ℝ, IdentDistrib (fun ω ↦ quadraticValue A (X ω) - (A * M).trace)
      (fun z : I → ℝ ↦ ∑ i, w i * (z i ^ 2 - 1)) μ
      (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) := by
  classical
  obtain ⟨L,w,hl,hd,ht⟩ := covariance_diagonalization hm ha
  have hg := (gaussianVector_pi I).mulVec L
  rw [Matrix.mul_one, hl] at hg
  have hi := (h.identDistrib hg).comp (u := fun z ↦ quadraticValue A z - (A * M).trace)
    (by unfold quadraticValue; fun_prop)
  have he (z : I → ℝ) : quadraticValue A (L *ᵥ z) - (A * M).trace =
      ∑ i, w i * (z i ^ 2 - 1) := by
    rw [quadraticValue_mulVec, hd, ht]
    simp [quadraticValue, diagonal_apply, ite_mul, mul_sub, sum_sub_distrib, sq]
  exact ⟨w, by simpa only [Function.comp_def, id_eq, he] using hi⟩

end ELU
