/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Localization at each predictable variance increment

At p = 2 we can refine the blocks in Haeusler (2.16)–(2.26) to individual
increments. A weighted second-moment identity handles the remaining tail.
The comparison at the terminal sum then telescopes in inverse variance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω} {v d : ℝ}

/-- Squared spatial factor after separating the fourth moment. -/
noncomputable def clockWeight (s t : ℝ) := 1 / (t * (t+s^2)^2)

/-- Separate the fourth moment by completing a square. -/
theorem localizedThird_young {t : ℝ} (ht : 0 < t) (s y c : ℝ) :
    c * localizedThird (s,t) y ≤ c^2 * (y^2)^2 + 144 * clockWeight s t * y^2 := by
  have hr := Real.sqrt_pos.mpr ht
  have h : localizedThird (s,t) y = 24 * y^2 * (|y| / (Real.sqrt t * (t+s^2))) := by
    simp only [localizedThird, abs_div, abs_of_pos hr, div_pow, Real.sq_sqrt ht.le,
      pow_succ (|y| / Real.sqrt t) 2, sq_abs]
    field_simp
  have he : (|y| / (Real.sqrt t * (t+s^2)))^2 = clockWeight s t * y^2 := by
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt ht.le, clockWeight]
    ring
  rw [h, mul_assoc 144, ← he]
  nlinarith only [sq_nonneg (c*y^2 - 12*(|y| / (Real.sqrt t * (t+s^2))))]

/-- Inverse-variance increment times the terminal weight. -/
theorem clock_transfer {t q r : ℝ} (ht : 0 < t) (hq : 0 ≤ q) (hqt : q ≤ t)
    (hr : 0 < r) (hrt : r ≤ t) (s e : ℝ) :
    clockWeight s t * q ≤
      36 * (1 / (t * (r+e^2)) - 1 / ((t+q) * (r+e^2))) +
      clockWeight s t * (q / (2*t)) * ((s-e)^2 - (t+q)) := by
  let B := 1 / (t * (r+e^2)) - 1 / ((t+q) * (r+e^2))
  have be : B = q / (t * (t+q) * (r+e^2)) := by unfold B; field_simp; ring
  have bp : 0 ≤ B := by rw [be]; positivity
  have gp : 0 ≤ clockWeight s t := by unfold clockWeight; positivity
  have hp : 0 ≤ clockWeight s t * (q / (2*t)) := by positivity
  have he : clockWeight s t * (q / (2*t)) * (2*t) = clockWeight s t * q := by
    field_simp
  change _ ≤ 36 * B + _
  rcases le_total ((s-e)^2) (4*t) with h | h
  · have h1 : r+e^2 ≤ 9*(t+s^2) := by
      nlinarith only [h,hrt,sq_nonneg (2*s-e),sq_nonneg s]
    have h2 : (t+q)*(r+e^2) ≤ 18 * (t+s^2)^2 := by
      have hu : t+q ≤ 2*(t+s^2) := by nlinarith only [hqt,sq_nonneg s]
      exact (mul_le_mul hu h1 (by positivity) (by positivity)).trans_eq (by ring)
    have h3 : clockWeight s t * q ≤ 18 * B := by
      rw [be, clockWeight, one_div, inv_mul_eq_div, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ q*t by positivity)]
    have hl := mul_le_mul_of_nonneg_left
      (show -(2*t) ≤ (s-e)^2 - (t+q) by linarith [sq_nonneg (s-e)]) hp
    linarith only [he,hl,h3]
  · have hl := mul_le_mul_of_nonneg_left
      (show 2*t ≤ (s-e)^2 - (t+q) by linarith) hp
    linarith only [he,hl,bp]

/-- Combined bound in original variance units. The two signed differences
are centered after multiplication by the indicated predictable weights. -/
theorem clock_step {t a v r : ℝ} (hv : 0 < v) (hr : 0 < r) (hrt : r ≤ t)
    (ha : 0 ≤ a) (hat : a / v ≤ t) (s e y u R c : ℝ)
    (hu : s - e = u / Real.sqrt v) (hR : R / v ≤ t + a / v) :
    c * localizedThird (s,t) (y / Real.sqrt v) ≤
      c^2 / v^2 * (y^2)^2 +
      144/v * (clockWeight s t * (y^2-a) +
        clockWeight s t * (a/v / (2*t)) * (u^2-R)) +
      5184 * (1 / (t * (r+e^2)) - 1 / ((t+a/v) * (r+e^2))) := by
  have ht := hr.trans_le hrt
  have h := localizedThird_young ht s (y / Real.sqrt v) c
  have g := clock_transfer ht (div_nonneg ha hv.le) hat hr hrt s e
  have hp : 0 ≤ clockWeight s t * (a/v / (2*t)) := by unfold clockWeight; positivity
  rw [div_pow, Real.sq_sqrt hv.le] at h
  rw [hu, div_pow, Real.sq_sqrt hv.le] at g
  have h1 := mul_le_mul_of_nonneg_left hR hp
  linear_combination h + 144*g + 144*h1

end ELU
