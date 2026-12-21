/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.FiniteOptimizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regret bounds for calibrated scores on a finite set

A one-sided comparison for every score controls the selected
scale as well as the excess absolute bias. The other comparison
is needed only at the optimizer of absolute bias.
-/

@[expose] public section
namespace ELU

variable {I : Type*} [Fintype I] [Nonempty I] [LinearOrder I]
  {b score σ loss : I → ℝ} {u c D e a : ℝ}

/-- Score comparison with the greatest minimizer of absolute bias.
The term involving the scale stays on the left. -/
theorem bias_and_scale_le (hb : ∀ i, b i ≤ e) (he : 0 ≤ e)
    (hscore : ∀ i, c * σ i - e ≤ u + b i - score i)
    (ha : u + b (lastMin fun j ↦ |b j|) - score (lastMin fun j ↦ |b j|) ≤ a) :
    |b (lastMax score)| - |b (lastMin fun j ↦ |b j|)| + c * σ (lastMax score) ≤
      3 * e + a := by
  let k := lastMax score
  let j := lastMin fun i ↦ |b i|
  have hk : |b k| ≤ 2 * e - b k := abs_le.mpr ⟨by linarith, by linarith [hb k]⟩
  linarith only [hk, neg_le_abs (b j), hscore k, ha, le_lastMax_value score j]

/-- The deterministic conditional scale at the selected index
is controlled by the same comparison as absolute bias. -/
theorem selected_scale_le (hb : ∀ i, b i ≤ e) (he : 0 ≤ e) (hc : 0 < c)
    (hscore : ∀ i, c * σ i - e ≤ u + b i - score i)
    (ha : u + b (lastMin fun j ↦ |b j|) - score (lastMin fun j ↦ |b j|) ≤ a) :
    σ (lastMax score) ≤ (3 * e + a) / c := by
  rw [le_div_iff₀' hc]
  exact le_trans (le_add_of_nonneg_left (sub_nonneg.mpr
    (lastMin_value_le (fun j ↦ |b j|) (lastMax score)))) (bias_and_scale_le hb he hscore ha)

/-- Transfer to a loss between absolute bias and absolute bias plus
a scale bound. Its minimizer can differ from the bias minimizer. -/
theorem calibrated_regret (hb : ∀ i, b i ≤ e) (he : 0 ≤ e) (hc : 0 < c)
    (hσ : ∀ i, 0 ≤ σ i) (hD : 0 ≤ D)
    (hscore : ∀ i, c * σ i - e ≤ u + b i - score i)
    (ha : u + b (lastMin fun j ↦ |b j|) - score (lastMin fun j ↦ |b j|) ≤ a)
    (hl : ∀ i, |b i| ≤ loss i) (hu : ∀ i, loss i ≤ |b i| + D * (σ i + e)) :
    abs (|b (lastMax score)| - |b (lastMin fun j ↦ |b j|)|) ≤ 3 * e + a ∧
    |loss (lastMax score) - loss (lastMin loss)| ≤
      3 * e + a + D * ((3 * e + a) / c + e) := by
  let k := lastMax score
  have h := bias_and_scale_le hb he hscore ha
  have ht := selected_scale_le hb he hc hscore ha
  have h₁ : |b k| - |b (lastMin fun j ↦ |b j|)| ≤ 3 * e + a :=
    (le_add_of_nonneg_right (mul_nonneg hc.le (hσ k))).trans h
  rw [abs_of_nonneg (sub_nonneg.mpr (lastMin_value_le (fun j ↦ |b j|) k)),
    abs_of_nonneg (sub_nonneg.mpr (lastMin_value_le loss k))]
  refine ⟨h₁, ?_⟩
  have h₂ := (lastMin_value_le (fun j ↦ |b j|) (lastMin loss)).trans (hl _)
  linarith only [h₁, h₂, hu k, mul_le_mul_of_nonneg_left ht hD]

theorem lastMin_mul (hu : 0 < u) (f : I → ℝ) :
    lastMin (fun i ↦ u * f i) = lastMin f := by
  rw [lastMin_eq_iff]
  simp only [mul_le_mul_iff_right₀ hu, mul_lt_mul_iff_right₀ hu]
  exact (lastMin_eq_iff _ _).mp rfl

/-- Both comparisons after dividing by the common positive target.
The loss is already normalized. -/
theorem calibrated_relative_regret {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    (hu : 0 < u) (hc : 0 < c) (hD : 0 ≤ D)
    (hb : ∀ i, b i ≤ u * (K * r)) (hσ : ∀ i, 0 ≤ σ i)
    (hscore : ∀ i, c * σ i - u * (K * r) ≤ u + b i - score i)
    (ha : u + b (lastMin fun j ↦ |b j|) - score (lastMin fun j ↦ |b j|) ≤ u * (K * r))
    (hl : ∀ i, |b i| ≤ u * loss i)
    (hup : ∀ i, u * loss i ≤ |b i| + D * (σ i + u * (K * r))) :
    |(|b (lastMax score)| - |b (lastMin fun j ↦ |b j|)|) / u| ≤ 4 * K * r ∧
    |loss (lastMax score) - loss (lastMin loss)| ≤
      (4 * K + D * (4 * K / c + K)) * r := by
  obtain ⟨h₁,h₂⟩ := calibrated_regret (loss := fun i ↦ u * loss i)
    hb (by positivity) hc hσ hD hscore ha hl hup
  rw [lastMin_mul hu, ← mul_sub, abs_mul, abs_of_pos hu] at h₂
  rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
  exact ⟨h₁.trans_eq (by ring), le_of_mul_le_mul_left (h₂.trans_eq (by ring)) hu⟩

end ELU
