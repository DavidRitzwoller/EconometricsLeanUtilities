/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound on the gain from a quadratic penalty

Compare two centers and two nonnegative contributions to the
squared penalty. A bounded standardized deviation leaves a fixed
positive fraction of the scale after subtracting that deviation.
-/

@[expose] public section
open Real
namespace ELU

theorem sqrt_sq_add_transfer (x y a b : ℝ) (hb : 0 ≤ b) :
    √(x ^ 2 + a) ≤ √(y ^ 2 + b) + |x - y| + √(max 0 (a - b)) := by
  have hy : |y| ≤ √(y ^ 2 + b) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have h : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [add_comm]
    simpa only [sub_zero] using abs_sub_le x y 0
  have he := sq_sqrt (by positivity : 0 ≤ y ^ 2 + b)
  have hf := sq_sqrt (le_max_left 0 (a - b))
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith only [h, he, hf, sq_abs y, le_max_right 0 (a - b),
    mul_le_mul_of_nonneg_right hy (abs_nonneg (x - y)),
    mul_nonneg (show 0 ≤ √(y ^ 2 + b) + |x - y| by positivity) (sqrt_nonneg (max 0 (a - b)))]

noncomputable def penaltyGap (K c : ℝ) := √(K ^ 2 + c) - K

variable {K c S x : ℝ}

theorem penaltyGap_pos (hc : 0 < c) (K : ℝ) : 0 < penaltyGap K c :=
  sub_pos.mpr (lt_sqrt_of_sq_lt (lt_add_of_pos_right _ hc))

theorem penaltyGap_identity (hc : 0 < c) (K : ℝ) :
    penaltyGap K c ^ 2 + 2 * K * penaltyGap K c = c := by
  unfold penaltyGap
  nlinarith only [sq_sqrt (by positivity : 0 ≤ K ^ 2 + c)]

theorem penaltyGap_le (hc : 0 < c) (hS : 0 ≤ S) (hx : x ≤ K * S) :
    x + penaltyGap K c * S ≤ √(x ^ 2 + c * S ^ 2) := by
  have h₁ := congrArg (fun t ↦ t * S ^ 2) (penaltyGap_identity hc K)
  have h₂ := mul_le_mul_of_nonneg_right hx (mul_nonneg (penaltyGap_pos hc K).le hS)
  apply le_sqrt_of_sq_le
  nlinarith only [h₁,h₂]

end ELU
