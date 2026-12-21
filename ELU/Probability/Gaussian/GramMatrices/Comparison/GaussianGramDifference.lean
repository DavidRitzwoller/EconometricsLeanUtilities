/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing two Gram tails around a common independent reference
-/

@[expose] public section
open Real
namespace ELU

variable {d : ℕ} {a b c e L R : ℝ} (w : Fin d → ℝ) (δ : ℝ)

/-- A common bound for the remainders in two expansions. -/
theorem gaussianGramTail_linear_change (ha : |a - 1| + |c| ≤ R) (hb : |b - 1| + |e| ≤ R)
    (hR : R ≤ 1 / 2) (hL : 1 ≤ L) :
    |gaussianGramTail w δ a (c / a) - gaussianGramTail w δ b (e / b) -
      deriv (fun x ↦ gaussianGramTail w δ x 0) 1 * (a - b)| ≤
        2064 * R ^ 2 * quadraticLevel d L ^ 2 * ((gaussianGramTail w δ 1 0 + exp (-L)) *
          exp (16 * R * quadraticLevel d L)) := by
  let β := deriv (fun x ↦ gaussianGramTail w δ x 0) 1
  have he (x y z : ℝ) :
      x - y - β * (a - b) = (x - z - (a - 1) * β) - (y - z - (b - 1) * β) := by ring
  rw [he _ _ (gaussianGramTail w δ 1 0)]
  exact (abs_sub _ _).trans ((add_le_add (gaussianGramTail_remainder w δ ha hR hL)
    (gaussianGramTail_remainder w δ hb hR hL)).trans_eq (by ring))

/-- Separate the deterministic radius D from an additional nonnegative
radius r. The condition on D absorbs its exponential into a constant. -/
theorem gaussianGramTail_local_change {D r P : ℝ}
    (ha : |a - 1| + |c| ≤ 2 * (D + r)) (hb : |b - 1| + |e| ≤ 2 * D)
    (hr : 0 ≤ r) (hR : D + r ≤ 1 / 4) (hL : 1 ≤ L)
    (hd : 32 * D * quadraticLevel d L ≤ 1) (hp : gaussianGramTail w δ 1 0 + exp (-L) ≤ P) :
    |gaussianGramTail w δ a (c / a) - gaussianGramTail w δ b (e / b) -
      deriv (fun x ↦ gaussianGramTail w δ x 0) 1 * (a - b)| ≤
        16512 * exp 1 * P * quadraticLevel d L ^ 2 *
          ((D ^ 2 + r ^ 2) * exp (32 * quadraticLevel d L * r)) := by
  have h0 := add_nonneg (gaussianGramTail_range w δ 1 0).1 (exp_pos (-L)).le
  have hP := h0.trans hp
  have hx : exp (16 * (2 * (D + r)) * quadraticLevel d L) ≤
      exp 1 * exp (32 * quadraticLevel d L * r) := by
    rw [← exp_add, exp_le_exp]
    linarith only [hd]
  have hs : (2 * (D + r)) ^ 2 ≤ 8 * (D ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (D - r)]
  refine (gaussianGramTail_linear_change w δ ha (hb.trans (by linarith))
    (by linarith) hL).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2064)) (sq_nonneg _))
    (mul_le_mul hp hx (exp_pos _).le hP) (mul_nonneg h0 (exp_pos _).le) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end ELU
