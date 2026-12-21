/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Localization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Haeusler's martingale normal approximation at p = 2

Mourrat (2013), Theorem 1.1, equation (1.3). The constant in the fifth-power
bound is chosen before the sample space and the finite row.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u

/-- Optimizing the quadratic bound gives an estimate of order
d²(D+d)² for the fourth power. This implies the required absorption bound. -/
theorem clock_optimize {A D d : ℝ} (hd : 0 < d) (hD : 0 ≤ D)
    (h : ∀ c : ℝ, c * A ≤ 24*c^2*d^5 + 31104 / d^4 * (D+d)) :
    A^4 ≤ (4 * (96*31104)^2) * (D^3*d + d^4) := by
  have hs : A^2 ≤ (96*31104) * d * (D+d) := by
    have ht := h (A / (48*d^5))
    field_simp at ht
    linarith only [ht]
  have he : d^2 * (D+d)^2 ≤ 4 * (D^3*d+d^4) := by
    rcases le_total D d with hl | hl
    · have hu := pow_le_pow_left₀ (by positivity) (show D+d ≤ 2*d by linarith) 2
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg d),
        show 0 ≤ D^3*d by positivity]
    · have hu := pow_le_pow_left₀ (by positivity) (show D+d ≤ 2*D by linarith) 2
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg d),
        mul_le_mul_of_nonneg_right hl (show 0 ≤ D^2*d by positivity),
        show 0 ≤ d^4 by positivity]
  linarith only [pow_le_pow_left₀ (sq_nonneg A) hs 2,he]

/-- Localization for the completed, bounded row on the exact clock. -/
theorem haeusler_localized (A : Type u) [MeasurableSpace A] :
    HaeuslerLocalized A (4 * (96*31104)^2) := by
  intro ρ hρ n _ Z J v d hv hd _ row hq cost S D x
  let E := fun y ↦ |cdf (ρ.map S) y - cdf (gaussianReal 0 1) y|
  have he (y) : E y ≤ D := le_ciSup (f := E)
    ⟨1,by rintro _ ⟨z,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ y
  exact clock_optimize hd ((abs_nonneg _).trans (he 0))
    (fun c ↦ clock_localization hv hd row hq cost x c he)

/-- Haeusler's fourth-moment inequality with one universal constant.
All auxiliary estimates are discharged. The row itself need not be bounded
or have deterministic predictable variation. -/
theorem haeusler_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerFourth A C :=
  haeusler_uniform_of_localized ⟨4 * (96*31104)^2, by positivity, haeusler_localized⟩

end ELU
