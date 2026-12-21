import ELU.Asymptotics.Rates.ProductScale

open ELU Filter Real
open scoped Topology

-- Two ratio-consistent inputs give a ratio-consistent geometric mean.
example {T : Type*} {l : Filter T} {u v x y : T → ℝ}
    (hu : ∀ᶠ t in l, 0 < u t) (hv : ∀ᶠ t in l, 0 < v t)
    (hx : Tendsto (fun t ↦ x t / u t) l (𝓝 1))
    (hy : Tendsto (fun t ↦ y t / v t) l (𝓝 1)) :
    Tendsto (fun t ↦ √(x t * y t) / √(u t * v t)) l (𝓝 1) := by
  have hz : Tendsto (fun t ↦ √(u t * v t) / √(1 * u t * v t)) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu, hv] with t ht ht'
    rw [one_mul, div_self (by positivity)]
  simpa only [one_mul] using tendsto_sqrt_product_ratio
    (a := fun _ ↦ 1) (z := fun t ↦ √(u t * v t)) (Eventually.of_forall fun _ ↦ zero_lt_one)
      hu hv hx hy hz
