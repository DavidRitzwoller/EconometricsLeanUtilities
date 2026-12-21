/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.StochasticOrder.StochasticOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic orders from moment inequalities

Use first or second moments, including estimates established only
on a good event by comparison with a nonnegative majorant.
-/

@[expose] public section
open MeasureTheory Filter Real
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {l : Filter T} {X Y : (i : T) → Ω i → ℝ} {a : T → ℝ} {ε C : ℝ}

theorem eventBound_markov (ha : ∀ᶠ i in l, 0 < a i)
    (hp : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, 0 ≤ X i ω)
    (hi : ∀ᶠ i in l, Integrable (X i) (μ i))
    (hm : ∀ᶠ i in l, (∫ ω, X i ω ∂μ i) ≤ ε * a i) :
    EventBound μ l ε (fun i ω ↦ X i ω ≤ a i) := by
  unfold EventBound
  filter_upwards [ha,hp,hi,hm] with i h₁ h₂ h₃ h₄
  have hu := mul_meas_ge_le_integral_of_nonneg h₂ h₃ (a i)
  refine le_trans (measureReal_mono ?_) (le_of_mul_le_mul_left
    (hu.trans (h₄.trans_eq (mul_comm _ _))) h₁)
  exact fun _ h ↦ le_of_not_ge h

theorem eventBound_square (ha : ∀ᶠ i in l, 0 < a i)
    (hi : ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ 2) (μ i))
    (hm : ∀ᶠ i in l, (∫ ω, X i ω ^ 2 ∂μ i) ≤ ε * a i ^ 2) :
    EventBound μ l ε (fun i ω ↦ |X i ω| ≤ a i) := by
  unfold EventBound
  filter_upwards [ha,hi,hm] with i hp h₁ h₂
  have h₃ := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ sq_nonneg _) h₁ (a i ^ 2)
  refine le_trans (measureReal_mono ?_) (le_of_mul_le_mul_left
    (h₃.trans (h₂.trans_eq (mul_comm _ _))) (sq_pos_of_pos hp))
  intro ω hω
  exact (pow_le_pow_left₀ hp.le (le_of_not_ge hω) 2).trans_eq (sq_abs _)

theorem isBigOp_of_first (hC : 0 ≤ C) (ha : ∀ᶠ i in l, 0 < a i)
    (hi : ∀ᶠ i in l, Integrable (fun ω ↦ |X i ω|) (μ i))
    (hm : ∀ᶠ i in l, (∫ ω, |X i ω| ∂μ i) ≤ C * a i) : IsBigOp μ l X a := by
  intro ε hε
  let K := (C + 1) / ε
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,eventBound_markov (a := fun i ↦ K * |a i|) ?_
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _) hi ?_⟩
  · exact ha.mono fun i hp ↦ mul_pos hK (abs_pos.mpr hp.ne')
  · filter_upwards [ha,hm] with i hp hh
    rw [abs_of_pos hp, ← mul_assoc, show ε * K = C + 1 from mul_div_cancel₀ _ hε.ne']
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)

theorem isBigOp_of_second (hC : 0 ≤ C) (ha : ∀ᶠ i in l, 0 < a i)
    (hi : ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ 2) (μ i))
    (hm : ∀ᶠ i in l, (∫ ω, X i ω ^ 2 ∂μ i) ≤ C * a i ^ 2) : IsBigOp μ l X a := by
  intro ε hε
  let K := √((C + 1) / ε)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,eventBound_square (a := fun i ↦ K * |a i|) ?_ hi ?_⟩
  · exact ha.mono fun i hp ↦ mul_pos hK (abs_pos.mpr hp.ne')
  · filter_upwards [hm] with i hh
    unfold K
    rw [mul_pow, sq_abs, sq_sqrt (by positivity), ← mul_assoc, mul_div_cancel₀ _ hε.ne']
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end ELU
