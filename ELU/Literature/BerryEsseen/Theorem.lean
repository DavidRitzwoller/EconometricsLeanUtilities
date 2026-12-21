/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.BerryEsseen.UnitVariance
import Mathlib.Tactic.Ring

/-!
# Berry–Esseen for independent summands of positive total variance

Normalize the entire row by one positive standard deviation. No
division by an individual variance is required.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

/-- Feller, volume II, Chapter XVI, Section 5, Theorem 2, equation
(5.15), with a uniform absolute constant. -/
theorem berryEsseen : ∃ C : ℝ, 0 < C ∧ BerryEsseen C := by
  obtain ⟨C, hC, hc⟩ := berryEsseen_unit
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ m X hi h hm v r hv x
  let Y := fun i ω ↦ X i ω / √v
  have hs := sqrt_pos.mpr hv
  have hj : iIndepFun Y μ := hi.comp (fun _ z ↦ z / √v) (fun _ ↦ by fun_prop)
  have hy (i : Fin m) : MemLp (Y i) 3 μ := by
    simpa only [Y, div_eq_mul_inv] using (h i).mul_const (√v)⁻¹
  have h0 (i : Fin m) : (∫ ω, Y i ω ∂μ) = 0 := by
    unfold Y
    rw [integral_div, hm, zero_div]
  have h1 : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) = 1 := by
    simp only [Y, div_pow, sq_sqrt hv.le, integral_div, ← Finset.sum_div]
    exact div_self hv.ne'
  have h3 : (∑ i, ∫ ω, |Y i ω| ^ 3 ∂μ) = r / (√v) ^ 3 := by
    simp only [Y, abs_div, abs_of_pos hs, div_pow, integral_div, ← Finset.sum_div, r]
  have he := hc μ Y hj hy h0 h1 x
  rw [h3, ← mul_div_assoc] at he
  simpa only [Y, ← Finset.sum_div] using he

end ELU
