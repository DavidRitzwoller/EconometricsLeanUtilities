/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.WeightedGram
public import ELU.Asymptotics.ModerateDeviations.GaussianProductModerate

/-!
# Moderate deviations for a standardized Gaussian Gram entry

The two marginal variances, their correlation, the pair of coordinates,
and the weights may change with every row of the array.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)]
    {μ : (t : T) → Measure (Ω t)} {l : Filter T} {u : T → ℝ}
    {X Y : (t : T) → Ω t → ℝ}

/-- Eventual equality of rows leaves both moderate deviation limits unchanged. -/
theorem ModerateTails.congr (h : ModerateTails l μ X u) (he : ∀ᶠ t in l, X t = Y t) :
    ModerateTails l μ Y u := by
  refine ⟨?_, h.2.1.congr' ?_, h.2.2.congr' ?_⟩
  · filter_upwards [he, h.1] with t ht hp
    rwa [← ht]
  · filter_upwards [he] with t ht
    rw [ht]
  · filter_upwards [he] with t ht
    rw [ht]

/-- Moderate deviations for a weighted Gram average. The representation
can hold on the given spaces without introducing independent copies. -/
theorem moderateTails_gram [∀ t, IsProbabilityMeasure (μ t)]
    {I : T → Type*} [∀ t, Finite (I t)] {d : T → ℕ}
    {G : (t : T) → Ω t → Fin (d t) → I t → ℝ}
    {A : (t : T) → Matrix (I t) (I t) ℝ} {w : (t : T) → Fin (d t) → ℝ}
    {i k : (t : T) → I t} {ψ ρ : T → ℝ} {K : ℝ}
    (hg : ∀ t, GaussianArray (μ t) (G t) (A t) 1)
    (hx : ∀ t ω, X t ω = (∑ j, w t j * (G t ω j (i t) * G t ω j (k t))) / d t)
    (hu : Tendsto u l atTop) (hud : Tendsto (fun t ↦ u t / √(d t : ℝ)) l (𝓝 0))
    (h : ∀ᶠ t in l, 0 < A t (i t) (i t) ∧ 0 < A t (k t) (k t) ∧
      ψ t = √(A t (i t) (i t)) * √(A t (k t) (k t)) ∧
      ρ t = A t (i t) (k t) / ψ t ∧ 0 < (∑ j, w t j ^ 2) ∧
      ∀ j, |w t j / √(∑ r, w t r ^ 2)| ≤ K / √(d t : ℝ)) :
    ModerateTails l μ (fun t ω ↦ (X t ω - gramCenter (w t) (ψ t) (ρ t)) /
      gramScale (w t) (ψ t) (ρ t)) u := by
  let Z := fun t (j : Fin (d t)) (ω : Ω t) ↦
    (G t ω j (i t) * G t ω j (k t) / ψ t - ρ t) / √(1 + ρ t ^ 2)
  have hm (t : T) (j : Fin (d t)) : AEMeasurable (Z t j) (μ t) := by
    have hp := ((hg t).pair j (i t) (k t)).gaussian
    exact (((hp.fst.aemeasurable.mul hp.snd.aemeasurable).div_const _).sub_const _).div_const _
  refine (moderateTails_gaussianProduct (Z := Z) (w := w) (K := K) (ρ := ρ) hu hud hm ?_).congr ?_
  · filter_upwards [h] with t ht
    obtain ⟨ha, hb, hp, hr, hw, hm'⟩ := ht
    rw [hp] at hr
    refine ⟨?_, (hg t).indep_products (i t) (k t) _ _, ?_, hw, hm'⟩
    · rw [hr]
      exact ((hg t).pair ⟨0, weight_dim_pos hw⟩ (i t) (k t)).abs_corr_le ha hb
    · intro j
      dsimp only [Z]
      rw [hp]
      exact ((hg t).pair j (i t) (k t)).product_identDistrib ha hb hr
  · filter_upwards [h] with t ht
    obtain ⟨ha, hb, hp, _, hw, _⟩ := ht
    have hψ : 0 < ψ t := by rw [hp]; positivity
    funext ω
    rw [hx, standardize_gram hψ hw]

end ELU
