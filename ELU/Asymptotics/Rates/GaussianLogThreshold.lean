/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.GaussianCoordinateTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian tails on a logarithmic scale

Allow a varying coordinate scale. Choosing a fixed multiplier gives any
specified positive power of a small baseline probability. An additional
exponential term in its reciprocal is negligible at every polynomial rate.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

/-- A Gaussian tail probability expressed as a real power. The factor w
can depend on the dimension or on the covariance parameters. -/
theorem gaussian_abs_log_threshold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h : HasGaussianLaw X μ) (hm : μ[X] = 0) {C w v q : ℝ}
    (hc : 0 < C) (hw : 0 < w) (hv : 0 < v) (hv' : v ≤ 1) (hq : 0 < q)
    (hb : Var[X; μ] ≤ C * w ^ 2) :
    μ.real {ω | √(2 * C * q) * w * √(log v⁻¹) ≤ |X ω|} ≤ 2 * v ^ q := by
  have hl := Real.log_nonneg ((one_le_inv₀ hv).mpr hv')
  refine (gaussian_abs_tail h hm (by positivity) hb (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * C * q),
    Real.sq_sqrt hl, Real.rpow_def_of_pos hv, Real.log_inv]
  congr 2
  field_simp

/-- A fixed multiple of one higher power plus an exponential in the
reciprocal is negligible relative to the specified power. -/
theorem higher_power_exp_bound {T : Type*} {v : T → ℝ} {l : Filter T}
    (hp : ∀ t, 0 < v t) (hv : Tendsto v l (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (q B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, exp (-c / v t) + B * v t ^ (q + 1) ≤ ε * v t ^ q := by
  have hi : Tendsto (fun t ↦ (v t)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hv, Eventually.of_forall fun t ↦ hp t⟩)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q c hc).comp hi
  have ht := he.add (hv.const_mul B)
  rw [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with t htt
  have hpow := Real.rpow_pos_of_pos (hp t) q
  change (v t)⁻¹ ^ q * exp (-c * (v t)⁻¹) + B * v t < ε at htt
  rw [Real.inv_rpow (hp t).le, ← div_eq_mul_inv] at htt
  have hb := mul_le_mul_of_nonneg_right htt.le hpow.le
  rw [Real.rpow_add_one (hp t).ne']
  refine le_trans (le_of_eq ?_) hb
  rw [add_mul, mul_assoc _ (exp _), mul_comm (exp _),
    ← mul_assoc (v t ^ q)⁻¹, inv_mul_cancel₀ hpow.ne']
  ring

end ELU
