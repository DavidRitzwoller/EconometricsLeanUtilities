/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.ProjectedCovariance
public import ELU.Probability.Gaussian.Moments.UnitDirection
import Mathlib.Tactic.FieldSimp
/-!
# Residual covariance in terms of normalized coordinates
-/

@[expose] public section
open Finset Matrix Real
open scoped Matrix
namespace ELU

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}

/-- Normalize both coordinates by the same Euclidean length. -/
theorem unitDirection_products (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i k : Fin n) :
    unitDirection x i * (A *ᵥ unitDirection x) k = x i * (A *ᵥ x) k / ∑ l, x l ^ 2 := by
  have hn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hs : (∑ l, x l ^ 2) = x ⬝ᵥ x := by simp only [sq, dotProduct]
  rw [unitDirection, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt hn, hs, inv_mul_eq_div]

/-- Bound a residual covariance change by two mixed products and
one product of direction coordinates. The identity holds also at zero. -/
theorem residual_congruence_unit_le (ha : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0)
    (x : Fin n → ℝ) (hQ : |x ⬝ᵥ (A *ᵥ x)| ≤ C * (∑ l, x l ^ 2)) (i k : Fin n) :
    let P := Matrix.of (residualWeight x)
    let u := unitDirection x
    |(P * A * Pᵀ) i k - A i k| ≤ |u i * (A *ᵥ u) k| + |(A *ᵥ u) i * u k| + C * |u i * u k| := by
  dsimp only
  rw [residual_congruence_sub ha hz, unitDirection_products, mul_comm ((A *ᵥ unitDirection x) i)]
  have he := unitDirection_products 1 x i k
  rw [one_mulVec, one_mulVec] at he
  rw [unitDirection_products, he]
  let N := ∑ l, x l ^ 2
  have hn : 0 ≤ N := by unfold N; positivity
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div, abs_neg, mul_comm ((A *ᵥ x) i), abs_div, abs_div, ← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  · by_cases he : N = 0
    · simp [show (∑ l, x l ^ 2) = 0 from he]
    change |x ⬝ᵥ (A *ᵥ x) / N ^ 2 * x i * x k| ≤ C * |x i * x k / N|
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_of_nonneg hn, abs_of_nonneg (sq_nonneg N)]
    calc
      _ ≤ C * N / N ^ 2 * |x i| * |x k| := by gcongr
      _ = _ := by field_simp

end ELU
