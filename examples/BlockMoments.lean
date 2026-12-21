import ELU.Probability.Moments.BlockMoments

open ELU MeasureTheory Real

-- The truncation interval includes both endpoints.
example : clipIncrement 2 (-2) = -2 ∧ clipIncrement 2 2 = 2 ∧ clipIncrement 2 3 = 0 := by
  norm_num [clipIncrement]

-- The fourth power shift uses the same moment data as a first power shift.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin 2 → ℝ} {t K r : ℝ}
    (hx : ∀ i, AllMoments μ (fun ω ↦ X ω i))
    (hk : ∀ i (m : ℕ), 0 < m → lpNorm (fun ω ↦ X ω i) (2 * m) μ ≤ K * m)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (hs : 16 * exp 1 * K * t ≤ 1 / 2) :
    let R := fun ω ↦ finiteAbsMax (fun i ↦ clipIncrement r (X ω i))
    (∫ ω, R ω ^ 4 * exp (t * R ω) ∂μ) ≤ 2 * (5 ^ 4 * exp 4 * 2 * K ^ 4) := by
  have hm := weighted_block_moments (allMoments_const (μ := μ) (1 : ℝ))
    (B := 1) (by simp) hx hk r
  have hr := allMoments_finiteAbsMax (X := fun ω i ↦ clipIncrement r (X ω i))
    (μ := μ) (fun i ↦ (hx i).clip r)
  have hv := weighted_shifted_exp (allMoments_const (μ := μ) (1 : ℝ)).abs hr
    (fun _ ↦ abs_nonneg _) (fun _ ↦ finiteAbsMax_nonneg _) (by positivity : 0 ≤ (2 : ℝ))
    hK ht 4 (by norm_num; exact hs) (by simpa using hm)
  norm_num at hv ⊢
  exact hv.2
