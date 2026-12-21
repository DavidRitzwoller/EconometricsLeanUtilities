/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayCharacteristic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial decay of quadratic characteristic functions

Divide the columns into groups to obtain a fixed polynomial bound
from a product of determinant bounds.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {d : ℕ} {u : ℝ}

/-- For large dimension retain sixty-four factors, each giving at
least one power of the frequency bound. -/
theorem grouped_power_lower (hd : 128 ≤ d) (hu : 0 ≤ u) :
    (1 + u) ^ 64 ≤ (1 + 128 * u / d) ^ d := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : (d : ℝ) ≤ 128 * ((d / 64 : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ 128 * (d / 64) by omega)
  have hb : 1 + u ≤ (1 + 128 * u / d) ^ (d / 64) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 ≤ 128 * u / d by positivity]) _)
    rw [← mul_div_assoc, add_le_add_iff_left, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right he hu]
  refine (pow_le_pow_left₀ (by positivity) hb 64).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ}
  {A : Fin d → Matrix I I ℝ}

theorem arrayPhi_decay (hd : 128 ≤ d) (hu : 0 ≤ u)
    (hs : S.PosSemidef) (ha : ∀ j, (A j).IsHermitian)
    (hv : ∀ j, 128 * u ≤ 4 * d * (S * A j * S * A j).trace) :
    ‖arrayPhi A S‖ ≤ 1 / (1 + u) ^ 16 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl (j : Fin d) : 1 + 128 * u / d ≤ ‖quadraticDet S (A j)‖ ^ 2 := by
    refine le_trans ?_ (quadraticDet_lower hs (ha j)).1
    rw [add_le_add_iff_left, div_le_iff₀ hp]
    linarith only [hv j]
  have hl' := prod_le_prod₀ (s := univ) (fun _ _ ↦ by positivity : ∀ _ ∈ (univ : Finset (Fin d)),
    0 ≤ 1 + 128 * u / d) (fun j _ ↦ hl j)
  rw [prod_const, card_univ, Fintype.card_fin] at hl'
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) zero_le_one
  rw [mul_pow, ← pow_mul, one_pow]
  exact (mul_le_mul_of_nonneg_left ((grouped_power_lower hd hu).trans hl')
    (by positivity)).trans_eq (arrayPhi_fourth hs ha)

end ELU
