/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.CenteredQuadratic
public import ELU.Algebra.Projections.ResidualCovariance
import Mathlib.Tactic.FieldSimp

/-!
# Dimension and quadratic lower bound after centering
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}

theorem centering_trace_of_pos (hn : 0 < n) :
    (∑ i, centeringMatrix n i i) = (n : ℝ) - 1 := by
  simp only [centeringMatrix, Matrix.of_apply, centerWeight, ↓reduceIte, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem centered_mul_centering (A : Matrix (Fin n) (Fin n) ℝ) :
    centeringMatrix n * A * (centeringMatrix n)ᵀ * centeringMatrix n =
      centeringMatrix n * A * (centeringMatrix n)ᵀ := by
  rw [centering_transpose, Matrix.mul_assoc _ (centeringMatrix n), centering_mul_self]

/-- Transfer a lower quadratic bound to the range of the centering matrix. -/
theorem centered_quadratic_lower
    (hl : ∀ y : Fin n → ℝ, c * (∑ i, y i ^ 2) ≤ ∑ i, ∑ k, y i * A i k * y k)
    (x : Fin n → ℝ) :
    let H := centeringMatrix n
    c * ((H *ᵥ x) ⬝ᵥ (H *ᵥ x)) ≤ x ⬝ᵥ ((H * A * Hᵀ) *ᵥ x) := by
  intro H
  have he := real_quadratic_apply (H * A * Hᵀ) x
  rw [star_trivial, congruence_quadratic, show Hᵀ = H from centering_transpose n] at he
  rw [show Hᵀ = H from centering_transpose n, he]
  simpa only [sq, dotProduct] using hl (H *ᵥ x)

end ELU
