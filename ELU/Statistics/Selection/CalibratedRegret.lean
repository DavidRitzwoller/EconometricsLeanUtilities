/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.CalibratedChoice
public import ELU.Asymptotics.StochasticOrder.StochasticOrder
import Mathlib.Tactic.Positivity

/-!
# Joint stochastic regret bounds

Apply the score inequality on one event at each confidence level.
The constants may depend on the level. The rate is deterministic
but may depend on the row's population optimizer.
-/

@[expose] public section
open Filter MeasureTheory
namespace ELU

variable {J : Type*} [Fintype J] [Nonempty J] [LinearOrder J]

/-- Pointwise conditions for the score, absolute bias and loss comparisons.
The two optimal indices need not agree. -/
structure ScoreCalibration (u r K c D : ℝ) (b score σ loss : J → ℝ) : Prop where
  positive : ∀ j, b j ≤ u * (K * r)
  scale : ∀ j, 0 ≤ σ j
  coercive : ∀ j, c * σ j - u * (K * r) ≤ u + b j - score j
  optimizer : u + b (lastMin fun j ↦ |b j|) - score (lastMin fun j ↦ |b j|) ≤ u * (K * r)
  lower : ∀ j, |b j| ≤ u * loss j
  upper : ∀ j, u * loss j ≤ |b j| + D * (σ j + u * (K * r))

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {l : Filter T} {u r : T → ℝ} {score σ : (i : T) → Ω i → J → ℝ}
  {b loss : T → J → ℝ}

/-- Calibration on events of arbitrarily large probability suffices
for both the absolute bias and the loss regret bounds. -/
theorem calibrated_regret_order (hu : ∀ i, 0 < u i) (hr : ∀ᶠ i in l, 0 ≤ r i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K c D : ℝ, 0 < K ∧ 0 < c ∧ 0 ≤ D ∧
      EventBound μ l ε (fun i ω ↦ ScoreCalibration (u i) (r i) K c D
        (b i) (score i ω) (σ i ω) (loss i))) :
    IsBigOp μ l (fun i ω ↦
      (|b i (lastMax (score i ω))| - |b i (lastMin fun j ↦ |b i j|)|) / u i) r ∧
    IsBigOp μ l (fun i ω ↦ loss i (lastMax (score i ω)) - loss i (lastMin (loss i))) r := by
  constructor
  · intro ε hε
    obtain ⟨K,c,D,hK,hc,hD,hp⟩ := h ε hε
    refine ⟨4 * K, by positivity, hp.imp ?_⟩
    filter_upwards [hr] with i hi ω hw
    rw [abs_of_nonneg hi]
    exact (calibrated_relative_regret hi hK (hu i) hc hD hw.positive hw.scale hw.coercive
      hw.optimizer hw.lower hw.upper).1
  · intro ε hε
    obtain ⟨K,c,D,hK,hc,hD,hp⟩ := h ε hε
    refine ⟨4 * K + D * (4 * K / c + K), by positivity, hp.imp ?_⟩
    filter_upwards [hr] with i hi ω hw
    rw [abs_of_nonneg hi]
    exact (calibrated_relative_regret hi hK (hu i) hc hD hw.positive hw.scale hw.coercive
      hw.optimizer hw.lower hw.upper).2

end ELU
