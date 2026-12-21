/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic probability rates

On a diverging speed, fixed multiplicative constants in upper and
lower exponential bounds do not change the limit. Eventual positivity
is explicit, including when the initial probabilities are zero.
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace ELU

variable {T : Type*} {l : Filter T} {p q r v : T → ℝ} {a ε : ℝ}

/-- A logarithmic probability asymptotic with rate a and speed v. -/
def LogRate (l : Filter T) (p v : T → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ t in l, 0 < p t) ∧ Tendsto (fun t ↦ log (p t) / v t) l (𝓝 (-a))

/-- Quantitative bounds on probabilities for every fixed tolerance. -/
theorem LogRate.bounds (h : LogRate l p v a) (hv : Tendsto v l atTop) (hε : 0 < ε) :
    ∀ᶠ t in l, exp ((-a - ε) * v t) ≤ p t ∧ p t ≤ exp ((-a + ε) * v t) := by
  filter_upwards [h.1, hv.eventually (eventually_gt_atTop 0),
    h.2.eventually (lt_mem_nhds (sub_lt_self (-a) hε)),
    h.2.eventually (gt_mem_nhds (lt_add_of_pos_right (-a) hε))] with t hp ht hl hu
  exact ⟨(le_log_iff_exp_le hp).mp ((lt_div_iff₀ ht).mp hl).le,
    (log_le_iff_le_exp hp).mp ((div_lt_iff₀ ht).mp hu).le⟩

/-- Exponential bounds with constant factors 1/2 and 2 give the exact
logarithmic probability rate at a diverging speed. -/
theorem logRate_of_sandwich (hv : Tendsto v l atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l,
      exp ((-a - ε) * v t) / 2 ≤ p t ∧ p t ≤ 2 * exp ((-a + ε) * v t)) :
    LogRate l p v a := by
  have hp : ∀ᶠ t in l, 0 < p t := by
    filter_upwards [h 1 zero_lt_one] with t ht
    exact lt_of_lt_of_le (by positivity) ht.1
  refine ⟨hp, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    let ε := (-a - b) / 2
    have he : 0 < ε := by unfold ε; linarith
    filter_upwards [h ε he, hp, hv.eventually (eventually_gt_atTop 0),
      (hv.const_div_atTop (log 2)).eventually (gt_mem_nhds he)] with t ht ht' ht'' hs
    have hlog := Real.log_le_log (by positivity) ht.1
    rw [Real.log_div (exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    have hsmall := (div_lt_iff₀ ht'').mp hs
    rw [lt_div_iff₀ ht'']
    unfold ε at hlog hsmall
    linarith
  · intro b hb
    let ε := (b + a) / 2
    have he : 0 < ε := by unfold ε; linarith
    filter_upwards [h ε he, hp, hv.eventually (eventually_gt_atTop 0),
      (hv.const_div_atTop (log 2)).eventually (gt_mem_nhds he)] with t ht ht' ht'' hs
    have hlog := Real.log_le_log ht' ht.2
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at hlog
    have hsmall := (div_lt_iff₀ ht'').mp hs
    rw [div_lt_iff₀ ht'']
    unfold ε at hlog hsmall
    linarith

/-- A union of two events with the same logarithmic rate has that rate.
Only the elementary lower and upper bounds on the union are required. -/
theorem LogRate.between_sum (hp : LogRate l p v a) (hq : LogRate l q v a)
    (hv : Tendsto v l atTop) (hr : ∀ᶠ t in l, p t ≤ r t ∧ r t ≤ p t + q t) :
    LogRate l r v a := by
  refine logRate_of_sandwich hv fun ε hε ↦ ?_
  filter_upwards [hp.bounds hv hε, hq.bounds hv hε, hr] with t ht ht' ht''
  exact ⟨by linarith [ht.1, ht''.1, exp_pos ((-a - ε) * v t)],
    by linarith [ht.2, ht'.2, ht''.2]⟩

end ELU
