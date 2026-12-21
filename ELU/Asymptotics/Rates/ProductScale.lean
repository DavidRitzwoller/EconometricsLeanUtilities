/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Ratio consistency of a product under a square root
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace ELU

/-- Both estimated factors may be random and dependent. Only the
reference factors and multiplier need to be eventually positive. -/
theorem tendsto_sqrt_product_ratio {T : Type*} {l : Filter T} {u v x y a z : T → ℝ}
    (ha : ∀ᶠ t in l, 0 < a t) (hu : ∀ᶠ t in l, 0 < u t) (hv : ∀ᶠ t in l, 0 < v t)
    (hx : Tendsto (fun t ↦ x t / u t) l (𝓝 1))
    (hy : Tendsto (fun t ↦ y t / v t) l (𝓝 1))
    (hz : Tendsto (fun t ↦ z t / √(a t * u t * v t)) l (𝓝 1)) :
    Tendsto (fun t ↦ √(a t * x t * y t) / z t) l (𝓝 1) := by
  have hs : Tendsto (fun t ↦ √(a t * x t * y t) / √(a t * u t * v t)) l (𝓝 1) := by
    have he : Tendsto (fun t ↦ √(x t / u t * (y t / v t))) l (𝓝 1) := by
      simpa only [one_mul, sqrt_one] using (hx.mul hy).sqrt
    apply he.congr'
    filter_upwards [ha, hu, hv] with t hat hut hvt
    rw [← sqrt_div' _ (by positivity : 0 ≤ a t * u t * v t), mul_div_mul_comm,
      mul_div_mul_left _ _ hat.ne']
  have he := hs.div hz one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [ha, hu, hv] with t hat hut hvt
  exact div_div_div_cancel_right₀ (by positivity : √(a t * u t * v t) ≠ 0) _ _

end ELU
