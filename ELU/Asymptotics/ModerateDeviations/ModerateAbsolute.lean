/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.ModerateLevel
public import ELU.Asymptotics.ModerateDeviations.ModerateTails
import Mathlib.Tactic.Linarith

/-!
# Two-sided moderate deviations with moving locations and scales

Apply the standardized limit at the two adjusted levels separately.
A lower bound by one tail and the union bound give the absolute tail.
-/

@[expose] public section
open MeasureTheory Filter Real
open scoped Topology
namespace ELU

variable {T : Type*} {l : Filter T} {v m s σ τ : T → ℝ} {d : T → ℕ} {k : ℝ}
    {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)] {μ : (t : T) → Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (μ t)] {X : (t : T) → Ω t → ℝ}

/-- Passing from standardized moderate deviations to an absolute tail.
The hypotheses allow an arbitrary positive limiting level k, without
requiring equality of the adjusted upper and lower levels. -/
theorem logRate_abs_of_moderate (hv : Tendsto v l atTop)
    (hd : Tendsto (fun t ↦ v t / d t) l (𝓝 0)) (hk : 0 < k)
    (hσ : ∀ᶠ t in l, 0 < σ t) (hs : ∀ᶠ t in l, 0 < s t)
    (hτ : Tendsto (fun t ↦ τ t / (σ t * √(v t))) l (𝓝 k))
    (hm : Tendsto (fun t ↦ m t / (σ t * √(v t))) l (𝓝 0))
    (hr : Tendsto (fun t ↦ s t / σ t) l (𝓝 1))
    (h : ∀ u : T → ℝ, Tendsto u l atTop →
      Tendsto (fun t ↦ u t / √(d t : ℝ)) l (𝓝 0) →
      ModerateTails l μ (fun t ω ↦ (X t ω - m t) / s t) u) :
    LogRate l (fun t ↦ (μ t).real {ω | τ t ≤ |X t ω|}) v (k ^ 2 / 2) := by
  let u := fun t ↦ (τ t - m t) / s t
  let w := fun t ↦ (τ t - -m t) / s t
  let Z := fun t ω ↦ (X t ω - m t) / s t
  have hu : Tendsto (fun t ↦ u t / √(v t)) l (𝓝 k) :=
    shifted_level_limit hv hσ hτ hm hr
  have hn : Tendsto (fun t ↦ -m t / (σ t * √(v t))) l (𝓝 0) := by
    simpa only [neg_div, neg_zero] using hm.neg
  have hw : Tendsto (fun t ↦ w t / √(v t)) l (𝓝 k) :=
    shifted_level_limit hv hσ hτ hn hr
  obtain ⟨hu₁, hu₂⟩ := moderate_level_limits hv hd hk hu
  obtain ⟨hw₁, hw₂⟩ := moderate_level_limits hv hd hk hw
  have h₁ := h u hu₁ hu₂
  have h₂ := h w hw₁ hw₂
  have hp : LogRate l (fun t ↦ (μ t).real {ω | u t ≤ Z t ω}) v (k ^ 2 / 2) :=
    logRate_of_moderate_level hv hk hu (h₁.1.mono fun _ ht ↦ ht.1) h₁.2.1
  have hq : LogRate l (fun t ↦ (μ t).real {ω | Z t ω ≤ -w t}) v (k ^ 2 / 2) :=
    logRate_of_moderate_level hv hk hw (h₂.1.mono fun _ ht ↦ ht.2) h₂.2.2
  refine hp.between_sum hq hv ?_
  filter_upwards [hs] with t ht
  have he : {ω | τ t ≤ |X t ω|} = {ω | u t ≤ Z t ω} ∪ {ω | Z t ω ≤ -w t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, u, w, Z, ← neg_div,
      div_le_div_iff_of_pos_right ht, le_abs']
    constructor
    · rintro (ha | ha)
      · right; linarith
      · left; linarith
    · rintro (ha | ha)
      · right; linarith
      · left; linarith
  rw [he]
  exact ⟨measureReal_mono Set.subset_union_left, measureReal_union_le _ _⟩

end ELU
