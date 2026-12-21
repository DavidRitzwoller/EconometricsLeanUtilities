import ELU.Probability.Moments.MomentNorm
import ELU.Probability.Moments.MaximumMoment
import Mathlib.Tactic.NormNum

open ELU MeasureTheory

-- A product of two dependent factors with a second-moment weight.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hx : AllMoments μ X) (hy : AllMoments μ Y) :
    (∫ ω, |X ω| * |X ω * Y ω| ^ 2 ∂μ) ≤
      lpNorm X 2 μ * (lpNorm X 8 μ * lpNorm Y 8 μ) ^ 2 := by
  have hw := weighted_power_le (hx 2 (by simp)) (hx.mul hy) (q := 2) (by decide)
  have hh := lpNorm_mul_double (p := 4) (hx _ (by norm_num)) (hy _ (by norm_num))
  norm_num [-abs_mul] at hw hh
  simpa only [sq_abs] using hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hh 2) lpNorm_nonneg)

-- The two signs of the same quantity can occur in a maximum.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hx : MemLp X 2 μ) :
    lpNorm (fun ω ↦ max (X ω) (-X ω)) 2 μ ≤ 2 * lpNorm X 2 μ := by
  rw [two_mul]
  simpa using lpNorm_max_le hx hx.neg (by norm_num)
