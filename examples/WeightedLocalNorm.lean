import ELU.Analysis.Series.WeightedLocalNorm

open ELU MeasureTheory Real

-- Without a deterministic shift the coefficient is proportional to
-- the square of the moment scale, even with a dependent weight.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X R : Ω → ℝ} {t K : ℝ}
    (hx : AllMoments μ X) (hr : AllMoments μ R) (hp : ∀ ω, 0 ≤ R ω)
    (hk : 0 ≤ K) (ht : 0 ≤ t) (hs : 16 * exp 1 * K * (2 * t) ≤ 1 / 2)
    (hm : ∀ n : ℕ, (∫ ω, X ω ^ 2 * R ω ^ n ∂μ) ≤ (K * n) ^ n) :
    lpNorm (fun ω ↦ X ω * (R ω ^ 2 * exp (t * R ω))) 2 μ ≤
      √(4 * (256 * exp 4)) * K ^ 2 := by
  have he := (weighted_exponential_norm hx hr hp zero_le_one hk ht hs 0
    (by simpa using hm)).2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_one] at he
  refine he.trans_eq ?_
  rw [← mul_assoc, sqrt_mul (by positivity), show (4 : ℕ) = 2 * 2 by decide, pow_mul,
    sqrt_sq (sq_nonneg _)]
