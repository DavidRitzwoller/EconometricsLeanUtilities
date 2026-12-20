module

import ELU.Probability.ArrayFilter

open Filter MeasureTheory ELU
open scoped Topology

-- Joint convergence to constants requires no independence across statistics.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : (Σ n, Ω n) → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ n {w | ε < |X ⟨n,w⟩ - a|}) atTop (𝓝 0))
    (hy : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ n {w | ε < |Y ⟨n,w⟩ - b|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ μ n {w | ε < |X ⟨n,w⟩ / Y ⟨n,w⟩ - a / b|}) atTop (𝓝 0) :=
  (tendsto_arrayProbability_iff μ (X := fun x ↦ X x / Y x)).mp
    (((tendsto_arrayProbability_iff μ).mpr hx).div ((tendsto_arrayProbability_iff μ).mpr hy) hb)

-- A deterministic ratio with a zero denominator at the first index.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] :
    ArrayTendstoInProbabilityZero μ (fun n _ ↦ (1 : ℝ) / n) := by
  apply (array_tendsto_zero_iff_filter μ _ (fun _ ↦ aemeasurable_const)).mpr
  exact (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)).comp (arrayProbability_index μ)
