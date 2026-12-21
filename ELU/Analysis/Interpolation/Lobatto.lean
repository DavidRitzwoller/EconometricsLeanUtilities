/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The endpoint derivative on Chebyshev–Lobatto nodes

The derivative of the Chebyshev polynomial at one determines the
total absolute weight. This follows because the interpolation weights
alternate in sign at these nodes.
-/

@[expose] public section
open Polynomial Polynomial.Chebyshev Finset
namespace ELU

/-- The increasing nodes on the unit interval. -/
noncomputable def lobatto (L i : ℕ) : ℝ := (1 - node L i) / 2

theorem lobatto_mem (L i : ℕ) : lobatto L i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha,hb⟩ := node_mem_Icc (n := L) (i := i)
  unfold lobatto
  constructor <;> linarith

/-- Coefficients of the first derivative at one on the original
interval from minus one to one. -/
noncomputable def lobattoWeight (L i : ℕ) : ℝ :=
  let S := (range (L + 1)).erase i
  (∑ t ∈ S.powersetCard (L + 1 - 2), ∏ j ∈ t, (1 - node L j)) /
    ∏ j ∈ S, (node L i - node L j)

theorem lobatto_derivative {L : ℕ} (hL : 1 ≤ L) (P : ℝ[X]) (hP : P.natDegree ≤ L) :
    ∑ i ∈ range (L + 1), P.eval (node L i) * lobattoWeight L i = (derivative P).eval 1 := by
  have hd : P.degree < ((range (L + 1)).card : WithBot ℕ) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have he := Lagrange.eval_iterate_derivative_eq_sum (strictAntiOn_node L).injOn hd
    (show 1 < (range (L + 1)).card by simpa using (show 0 < L from hL)) 1
  simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, one_mul, card_range] at he
  rw [he]
  apply sum_congr rfl
  intro i _
  unfold lobattoWeight
  dsimp only
  ring

theorem lobattoWeight_sign {L i : ℕ} (hi : i ≤ L) :
    0 ≤ (-1 : ℝ) ^ i * lobattoWeight L i := by
  let S := (range (L + 1)).erase i
  let D := ∏ j ∈ S, (node L i - node L j)
  have hd : 0 < (-1 : ℝ) ^ i * D := zero_lt_prod_node_sub_node hi
  have ht : 0 ≤ (-1 : ℝ) ^ i / D := by
    rw [div_eq_mul_inv]
    simpa only [mul_inv, ← inv_pow, inv_neg, inv_one] using (inv_pos.mpr hd).le
  unfold lobattoWeight
  dsimp only
  rw [← mul_div_assoc, mul_comm ((-1 : ℝ) ^ i), mul_div_assoc]
  exact mul_nonneg (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦
    sub_nonneg.mpr node_mem_Icc.2) ht

theorem lobattoWeight_mass {L : ℕ} (hL : 1 ≤ L) :
    ∑ i ∈ range (L + 1), |lobattoWeight L i| = (L : ℝ) ^ 2 := by
  have he := lobatto_derivative hL (T ℝ L) (by simp [natDegree_T])
  have hd : (derivative (T ℝ L)).eval 1 = (L : ℝ) ^ 2 := by
    simpa [T_eval_one] using iterate_derivative_T_eval_one_recurrence (R := ℝ) L 0
  rw [← hd, ← he]
  apply sum_congr rfl
  intro i hi
  have hl := mem_range_succ_iff.mp hi
  rw [eval_T_real_node (mem_Iic.mpr hl), ← abs_of_nonneg (lobattoWeight_sign hl),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end ELU
