/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith

/-!
# Uniform distribution function bounds for two-sided tails

Taking left limits allows atoms in both laws. The event includes both
endpoints and has probability one for every nonpositive threshold.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ELU

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ}

/-- Strict distribution functions are the left limits of weak ones. -/
theorem tendsto_cdf_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (cdf μ) (𝓝[<] x) (𝓝 (μ.real (Iio x))) := by
  have h := (monotone_cdf μ).tendsto_leftLim x
  have hn := ge_of_tendsto h (Eventually.of_forall (cdf_nonneg μ))
  have he := (cdf μ).measure_Iio (tendsto_cdf_atBot μ) x
  rw [measure_cdf, sub_zero] at he
  rwa [measureReal_def, he, ENNReal.toReal_ofReal hn]

/-- A common error bound for closed half-lines also holds for open ones. -/
theorem strict_cdf_error (h : ∀ x, |cdf μ x - cdf ν x| ≤ r) (x : ℝ) :
    |μ.real (Iio x) - ν.real (Iio x)| ≤ r :=
  le_of_tendsto ((tendsto_cdf_Iio μ x).sub (tendsto_cdf_Iio ν x)).abs
    (Eventually.of_forall h)

/-- Exact decomposition at a positive threshold. -/
theorem abs_tail_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ : ℝ} (hd : 0 < δ) :
    μ.real {z | δ ≤ |z|} = cdf μ (-δ) + 1 - μ.real (Iio δ) := by
  have hs : Iic (-δ) ⊆ Iio δ := Iic_subset_Iio.mpr (by linarith)
  have he : {z : ℝ | δ ≤ |z|} = (Iio δ \ Iic (-δ))ᶜ := by
    ext z
    change δ ≤ |z| ↔ ¬(z < δ ∧ ¬z ≤ -δ)
    rw [← not_lt (a := |z|) (b := δ), abs_lt, not_le, and_comm]
  rw [he, measureReal_compl (measurableSet_Iio.diff measurableSet_Iic),
    probReal_univ, measureReal_sdiff hs measurableSet_Iic, cdf_eq_real]
  linarith

/-- Transfer of a uniform Kolmogorov error to both closed tails. -/
theorem abs_tail_error_of_cdf (h : ∀ x, |cdf μ x - cdf ν x| ≤ r) (δ : ℝ) :
    |μ.real {z | δ ≤ |z|} - ν.real {z | δ ≤ |z|}| ≤ 2 * r := by
  rcases le_or_gt δ 0 with hd | hd
  · have he : {z : ℝ | δ ≤ |z|} = univ :=
      eq_univ_of_forall fun z ↦ hd.trans (abs_nonneg z)
    rw [he, probReal_univ, probReal_univ, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (h 0))
  rw [abs_tail_eq_cdf μ hd, abs_tail_eq_cdf ν hd, abs_le]
  constructor <;> linarith only [(abs_le.mp (h (-δ))).1, (abs_le.mp (h (-δ))).2,
    (abs_le.mp (strict_cdf_error h δ)).1, (abs_le.mp (strict_cdf_error h δ)).2]

end ELU
