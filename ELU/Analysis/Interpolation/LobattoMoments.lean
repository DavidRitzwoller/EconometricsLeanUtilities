/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Interpolation.Lobatto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Signed weights with only a first moment

Transport the derivative at one by the affine map from the Chebyshev
interval to the unit interval. On polynomials of degree at most L the
resulting signed sum is differentiation at zero.
-/

@[expose] public section
open Polynomial Finset
namespace ELU

noncomputable def lobattoSigned (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  -2 * lobattoWeight L i

theorem lobattoSigned_abs {L : ℕ} (hL : 1 ≤ L) :
    ∑ i, |lobattoSigned L i| = 2 * (L : ℝ) ^ 2 := by
  simp only [lobattoSigned, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Finset.mul_sum]
  rw [← lobattoWeight_mass hL, ← Fin.sum_univ_eq_sum_range]

theorem lobattoSigned_moment {L k : ℕ} (hL : 1 ≤ L) (hk : k ≤ L) :
    ∑ i, lobattoSigned L i * lobatto L i ^ k = if k = 1 then 1 else 0 := by
  let P : ℝ[X] := (1 - X) * C (1 / 2)
  have hp : P.natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  have hd : (P ^ k).natDegree ≤ L :=
    (natDegree_pow_le_of_le k hp).trans (by simpa using hk)
  have he (i : ℕ) : (P ^ k).eval (Polynomial.Chebyshev.node L i) = lobatto L i ^ k := by
    rw [eval_pow]
    unfold P lobatto
    rw [eval_mul, eval_sub, eval_one, eval_X, eval_C, ← div_eq_mul_one_div]
  calc
    _ = -2 * ∑ i ∈ range (L + 1), (P ^ k).eval (Polynomial.Chebyshev.node L i) *
        lobattoWeight L i := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [he, lobattoSigned]
      ring
    _ = _ := by
      rw [lobatto_derivative hL _ hd]
      rcases k with _ | _ | k
      · simp
      · simp [P, derivative_mul]
      · rw [derivative_pow, eval_mul, eval_mul, eval_pow]
        simp [P]

theorem lobattoSigned_zero {L : ℕ} (hL : 1 ≤ L) : ∑ i, lobattoSigned L i = 0 := by
  simpa using lobattoSigned_moment hL (Nat.zero_le L)

end ELU
