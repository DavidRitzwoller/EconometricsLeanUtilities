/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.GramSecondMoment
public import ELU.Algebra.Projections.FrobeniusProjection
import Mathlib.Tactic.Ring

/-!
# Expected squared lengths of rows of a transformed Gram matrix
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

omit [Fintype I] in
theorem rowGram_transpose (x : J → I → ℝ) :
    (Matrix.of (rowGram x))ᵀ = Matrix.of (rowGram x) := by
  change ((Matrix.of x)ᵀ * Matrix.of x)ᵀ = (Matrix.of x)ᵀ * Matrix.of x
  rw [transpose_mul, transpose_transpose]

theorem rowGram_congruence (P : Matrix K I ℝ) (x : J → I → ℝ) :
    Matrix.of (rowGram (mixRows P x)) = P * Matrix.of (rowGram x) * Pᵀ := by
  have he : (Matrix.of (mixRows P x))ᵀ = P * (Matrix.of x)ᵀ := rfl
  change (Matrix.of (mixRows P x))ᵀ * Matrix.of (mixRows P x) =
    P * ((Matrix.of x)ᵀ * Matrix.of x) * Pᵀ
  rw [he, ← transpose_transpose (Matrix.of (mixRows P x)), he, transpose_mul,
    transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- A fixed row of the left factor tests the second moment matrix. -/
theorem GaussianArray.integral_rowGram_row_sq (h : GaussianArray μ X A B)
    (D : Matrix K I ℝ) (i : K) :
    (∫ ω, ∑ k, (D * Matrix.of (rowGram (X ω))) i k ^ 2 ∂μ) =
      (∑ a, ∑ b, B a b ^ 2) * A.trace * (D * A * Dᵀ) i i +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * (D * (A * A) * Dᵀ) i i := by
  let Q := fun (j l : I) ω ↦ ∑ k, rowGram (X ω) j k * rowGram (X ω) k l
  have hi (j l : I) : Integrable (fun ω ↦ D i j * Q j l ω * D i l) μ := by
    refine Integrable.mul_const (Integrable.const_mul ?_ _) _
    exact integrable_finsetSum _ fun k _ ↦
      (h.rowGram_memLp j k).integrable_mul (h.rowGram_memLp k l)
  have he (ω : Ω) : (∑ k, (D * Matrix.of (rowGram (X ω))) i k ^ 2) =
      ∑ j, ∑ l, D i j * Q j l ω * D i l := by
    rw [mul_row_sq_eq_congruence D (rowGram_transpose _) i, congruence_apply]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun l _ ↦ hi j l)),
    congruence_apply, congruence_apply]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ (fun l _ ↦ hi j l)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]
  unfold Q
  rw [h.rowGram_second_moment]
  ring

end ELU
