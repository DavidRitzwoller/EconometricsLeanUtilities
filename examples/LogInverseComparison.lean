import ELU.Asymptotics.Rates.LogInverseComparison

open ELU Real Filter Topology

-- A variance smaller than a reciprocal dimension inherits the same
-- logarithmic rate with any nonnegative multiplier.
example {ι : Type*} {l : Filter ι} {a v n : ι → ℝ} (hn : Tendsto n l atTop)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, 0 < v i) (hb : ∀ i, v i ≤ 1 / n i)
    (hr : Tendsto (fun i ↦ a i / n i ^ 2 * log (n i)) l (𝓝 0)) :
    Tendsto (fun i ↦ a i * v i ^ 2 * log (v i)⁻¹) l (𝓝 0) := by
  apply tendsto_sq_log_inv_of_le (Eventually.of_forall hv) (Eventually.of_forall hb)
    (tendsto_const_nhds.div_atTop hn) (Eventually.of_forall ha)
  simpa only [one_div, inv_inv, inv_pow, ← div_eq_mul_inv] using hr
