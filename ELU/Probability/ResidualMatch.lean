/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import ELU.Algebra.UniformMatching
public import ELU.Probability.ArrayCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A matching covariance on the orthogonal complement of constants

Keep the ambient coordinates and set the perturbation to zero on the
constant direction. Adding the identity gives independent standard
noise in that direction.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {R D : Type*} {n : ℕ} (e : Pairing R (Fin n))

noncomputable def meanProjection (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun _ _ ↦ 1 / n

noncomputable def residualMatch := matchMatrix e - meanProjection n

theorem matchMatrix_hermitian : (matchMatrix e).IsHermitian := by
  ext i j
  exact matchMatrix_symm e j i

theorem meanProjection_hermitian (n : ℕ) : (meanProjection n).IsHermitian := by
  ext i j
  rfl

theorem residualMatch_hermitian : (residualMatch e).IsHermitian :=
  (matchMatrix_hermitian e).sub (meanProjection_hermitian _)

theorem meanProjection_mulVec (x : Fin n → ℝ) (i : Fin n) :
    (meanProjection n *ᵥ x) i = sampleMean x := by
  simp only [Matrix.mulVec, dotProduct, meanProjection, Matrix.of_apply, ← Finset.mul_sum,
    sampleMean]
  ring

theorem residualMatch_mulVec (x : Fin n → ℝ) (i : Fin n) :
    (residualMatch e *ᵥ x) i = center x (pairPartner e i) := by
  rw [residualMatch, sub_mulVec, Pi.sub_apply, meanProjection_mulVec, center]
  exact congrArg (· - sampleMean x) (matchMatrix_mul e i x)

theorem residualMatch_quadratic (x : Fin n → ℝ) :
    x ⬝ᵥ (residualMatch e *ᵥ x) = ∑ i, center x i * center x (pairPartner e i) := by
  have hs : ∑ i, center x (pairPartner e i) = 0 :=
    (Equiv.sum_comp (pairPartner e) (center x)).trans (sum_center x)
  simp only [dotProduct, residualMatch_mulVec]
  conv_rhs =>
    arg 2
    ext i
    lhs
    rw [center]
  rw [show (∑ i, (x i - sampleMean x) * center x (pairPartner e i)) =
      (∑ i, x i * center x (pairPartner e i)) -
      sampleMean x * ∑ i, center x (pairPartner e i) by
    simp only [sub_mul, sum_sub_distrib, Finset.mul_sum]]
  rw [hs, mul_zero, sub_zero]

theorem residualMatch_bound (x : Fin n → ℝ) :
    |x ⬝ᵥ (residualMatch e *ᵥ x)| ≤ ∑ i, x i ^ 2 := by
  rw [residualMatch_quadratic]
  exact (pairPartner_bound e _).trans (sum_sq_center_le x)

theorem residualMatch_psd {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u • residualMatch e).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.add ((residualMatch_hermitian e).smul (star_trivial _))) fun x ↦ ?_
  rw [star_trivial, add_mulVec, one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hb : |u * (x ⬝ᵥ (residualMatch e *ᵥ x))| ≤ ∑ i, x i ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (residualMatch_bound e x)
  have he : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, sq]
  rw [he]
  linarith [(abs_le.mp hb).1]

theorem residualMatch_array [Fintype R] [Fintype D] [DecidableEq D] (z : D × Fin n → ℝ)
    (u : ℝ) :
    z ⬝ᵥ (arrayCopies D (1 + u • residualMatch e) *ᵥ z) =
      z ⬝ᵥ z + 2 * (u * matchForm e (arrayCopies D (centeringMatrix n) *ᵥ z)) := by
  rw [arrayCopies_quadratic, mul_left_comm (2 : ℝ), twice_matchForm]
  simp only [add_mulVec, one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, residualMatch_quadratic, arrayCopies_center, sum_add_distrib, ← Finset.mul_sum]
  simp only [dotProduct, Fintype.sum_prod_type]

end ELU
