/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.LogRate
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Perturbing a moderate deviation threshold

A vanishing location shift at the target level and a relative scale
converging to one preserve the asymptotic level of each signed tail.
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace ELU

variable {T : Type*} {l : Filter T} {p v u m s σ τ : T → ℝ}
    {d : T → ℕ} {k : ℝ}

/-- A threshold of asymptotic size k times the square root of the speed
diverges and is small relative to the square root of the dimension. -/
theorem moderate_level_limits (hv : Tendsto v l atTop)
    (hd : Tendsto (fun t ↦ v t / d t) l (𝓝 0)) (hk : 0 < k)
    (hu : Tendsto (fun t ↦ u t / √(v t)) l (𝓝 k)) :
    Tendsto u l atTop ∧ Tendsto (fun t ↦ u t / √(d t : ℝ)) l (𝓝 0) := by
  constructor
  · refine (hu.pos_mul_atTop hk (Real.tendsto_sqrt_atTop.comp hv)).congr' ?_
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with t ht
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne'
  · have h := hu.mul hd.sqrt
    rw [Real.sqrt_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with t ht
    rw [Real.sqrt_div ht.le, ← mul_div_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']

/-- Change from normalization by the squared level to normalization by
the speed. -/
theorem logRate_of_moderate_level (hv : Tendsto v l atTop) (hk : 0 < k)
    (hu : Tendsto (fun t ↦ u t / √(v t)) l (𝓝 k))
    (hp : ∀ᶠ t in l, 0 < p t)
    (hr : Tendsto (fun t ↦ log (p t) / u t ^ 2) l (𝓝 (-(1 / 2)))) :
    LogRate l p v (k ^ 2 / 2) := by
  have h := hr.mul (hu.pow 2)
  rw [show -(1 / 2 : ℝ) * k ^ 2 = -(k ^ 2 / 2) by ring] at h
  refine ⟨hp, h.congr' ?_⟩
  filter_upwards [hv.eventually (eventually_gt_atTop 0),
    hu.eventually (lt_mem_nhds hk)] with t ht ht'
  have hp' : 0 < u t := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr ht)).mp ht'
  rw [div_pow, Real.sq_sqrt ht.le, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Exact threshold adjustment for a negligible centering term and a
relative standard deviation converging to one. -/
theorem shifted_level_limit (hv : Tendsto v l atTop) (hσ : ∀ᶠ t in l, 0 < σ t)
    (hτ : Tendsto (fun t ↦ τ t / (σ t * √(v t))) l (𝓝 k))
    (hm : Tendsto (fun t ↦ m t / (σ t * √(v t))) l (𝓝 0))
    (hs : Tendsto (fun t ↦ s t / σ t) l (𝓝 1)) :
    Tendsto (fun t ↦ (τ t - m t) / s t / √(v t)) l (𝓝 k) := by
  have ht := (hτ.sub hm).div hs one_ne_zero
  rw [sub_zero, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hσ, hv.eventually (eventually_gt_atTop 0)] with t ht' hv'
  simp only [Pi.div_apply, ← sub_div]
  field_simp

end ELU
