/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail
public import ELU.Asymptotics.ModerateDeviations.WeightedGramModerate
public import ELU.Asymptotics.ModerateDeviations.ModerateAbsolute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic rates for weighted products of independent Gaussian pairs
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
namespace ELU

variable {T : Type*} {d : T → ℕ} {w : (t : T) → Fin (d t) → ℝ}
  {l : Filter T} {v τ p q : T → ℝ} {K k a : ℝ}

/-- The threshold may move with the array. Only its limiting standardized
ratio is needed. -/
theorem gaussianGramTail_rate (hv : Tendsto v l atTop)
    (hd : Tendsto (fun t ↦ v t / (d t : ℝ)) l (𝓝 0)) (hk : 0 < k)
    (hτ : Tendsto (fun t ↦ τ t / (gramScale (w t) 1 0 * √(v t))) l (𝓝 k))
    (hw : ∀ᶠ t in l, 0 < (∑ j, w t j ^ 2) ∧
      ∀ j, |w t j / √(∑ r, w t r ^ 2)| ≤ K / √(d t : ℝ)) :
    LogRate l (fun t ↦ gaussianGramTail (w t) (τ t) 1 0) v (k ^ 2 / 2) := by
  have hs := hw.mono fun t ht ↦ gramScale_pos zero_lt_one ht.1 0
  refine logRate_abs_of_moderate (Ω := fun t ↦ Fin (d t) → ℝ × ℝ)
    (μ := fun t ↦ Measure.pi fun _ : Fin (d t) ↦ standardPair)
    (X := fun t ↦ gaussianGram (w t) 1 0) (σ := fun t ↦ gramScale (w t) 1 0)
    (s := fun t ↦ gramScale (w t) 1 0) (m := fun _ ↦ 0) (τ := τ)
    hv hd hk hs hs hτ (by simp only [zero_div]; exact tendsto_const_nhds) ?_ ?_
  · exact tendsto_const_nhds.congr' (hs.mono fun t ht ↦ (div_self ht.ne').symm)
  · intro u hu hud
    have ht := moderateTails_standardPair (w := w) (ρ := fun _ ↦ 0) (K := K) hu hud
      (hw.mono fun t h ↦ ⟨by norm_num,h⟩)
    refine ht.congr (hw.mono fun t h ↦ ?_)
    funext z
    have he := standardize_gram zero_lt_one h.1 0 (fun j ↦ gaussianProduct 0 (z j))
    simpa only [gaussianGram, gramCenter, standardizedProduct, one_mul, zero_mul,
      zero_div, sub_zero, div_one, one_div, inv_mul_eq_div] using he.symm

/-- The event with twice the logarithmic rate has probability at most
p times the square root of p, even after a fixed factor of two. -/
theorem LogRate.double_le_mul_sqrt (hp : LogRate l p v a) (hq : LogRate l q v (2 * a))
    (hv : Tendsto v l atTop) (ha : 0 < a) :
    ∀ᶠ t in l, 2 * q t ≤ p t * √(p t) := by
  have he : 0 < a / 10 := by positivity
  filter_upwards [hp.bounds hv he, hq.bounds hv he, hp.1, hq.1,
    hv.eventually (eventually_ge_atTop (4 * log 2 / a))] with t h1 h2 h3 h4 h5
  have h6 := (div_le_iff₀ ha).mp h5
  have h7 : (2 * q t) ^ 2 ≤ (p t * √(p t)) ^ 2 := by
    rw [mul_pow (p t), sq_sqrt h3.le, ← pow_succ]
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_mul (by norm_num)
      h4.ne', log_pow]
    norm_num
    have hu := (log_le_iff_le_exp h4).mpr h2.2
    have hl := (le_log_iff_exp_le h3).mpr h1.1
    linarith
  exact le_of_sq_le_sq h7 (by positivity)

/-- At positive logarithmic rate the probability vanishes. -/
theorem LogRate.tendsto_zero (hp : LogRate l p v a)
    (hv : Tendsto v l atTop) (ha : 0 < a) : Tendsto p l (𝓝 0) := by
  have he : -a + a / 2 < 0 := by linarith
  refine squeeze_zero' (hp.1.mono fun t ht ↦ ht.le)
    ((hp.bounds hv (show 0 < a / 2 by positivity)).mono fun t ht ↦ ht.2) ?_
  exact tendsto_exp_atBot.comp (hv.const_mul_atTop_of_neg he)

end ELU
