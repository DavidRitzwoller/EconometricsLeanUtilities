/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.GaussianQuartile
public import ELU.Statistics.EmpiricalDistributions.EmpiricalInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variance fitted by the Gaussian interquartile range
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

variable {I : Type*} [Fintype I]

/-- Square of the empirical interquartile range divided by the squared
interquartile range of the standard normal distribution. -/
noncomputable def gaussianIQRVariance (X : I → ℝ) :=
  1 / 4 * (1 / stdGaussianQuartile ^ 2) *
    (empiricalQuantile X (3 / 4) - empiricalQuantile X (1 / 4)) ^ 2

theorem gaussianIQRVariance_nonneg (X : I → ℝ) : 0 ≤ gaussianIQRVariance X := by
  unfold gaussianIQRVariance
  positivity

theorem measurable_gaussianIQRVariance [Nonempty I] {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → I → ℝ} (hm : ∀ i, Measurable (fun ω ↦ Y ω i)) :
    Measurable (fun ω ↦ gaussianIQRVariance (Y ω)) := by
  unfold gaussianIQRVariance
  exact measurable_const.mul (((measurable_empiricalQuantile hm (by norm_num)).sub
    (measurable_empiricalQuantile hm (by norm_num))).pow_const _)

variable {T : Type*} {J : T → Type*} [∀ t, Fintype (J t)] [∀ t, Nonempty (J t)]
  {l : Filter T} {v : T → ℝ} {X : (t : T) → J t → ℝ}

theorem tendsto_gaussianIQRVariance (hv : ∀ᶠ t in l, 0 < v t)
    (h : ∀ x, Tendsto (fun t ↦ empiricalCDF (X t) (x * √(v t))) l
      (𝓝 (cdf (gaussianReal 0 1) x))) :
    Tendsto (fun t ↦ gaussianIQRVariance (X t) / v t) l (𝓝 1) := by
  have hp : ∀ᶠ t in l, 0 < √(v t) := hv.mono fun _ hu ↦ Real.sqrt_pos.mpr hu
  have h1 := tendsto_empiricalQuantile_div hp h strictMono_stdGaussian_cdf
    (by norm_num) stdGaussian_lower_quartile
  have h3 := tendsto_empiricalQuantile_div hp h strictMono_stdGaussian_cdf
    (by norm_num) stdGaussianQuartile_spec.2
  have ht := ((h3.sub h1).pow 2).const_mul (1 / 4 * (1 / stdGaussianQuartile ^ 2))
  have he : 1 / 4 * (1 / stdGaussianQuartile ^ 2) *
      (stdGaussianQuartile - -stdGaussianQuartile) ^ 2 = (1 : ℝ) := by
    have := stdGaussianQuartile_spec.1
    field_simp
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hv] with t ht
  dsimp only [gaussianIQRVariance]
  rw [← sub_div, div_pow, sq_sqrt ht.le, mul_div_assoc]

end ELU
