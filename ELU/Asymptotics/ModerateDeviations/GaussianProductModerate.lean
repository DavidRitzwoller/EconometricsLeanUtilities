/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.ModerateTails
public import ELU.Probability.Gaussian.Moments.GaussianProductExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted Gaussian product moderate deviations

The correlation may vary throughout the closed interval. No parameter is
fixed across rows apart from a common bound on the normalized weights.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

/-- Normalizing any nonzero array by its Euclidean length gives unit
sum of squared coefficients. -/
theorem sum_normalized_sq {J : Type*} [Fintype J] {w : J → ℝ}
    (hw : 0 < ∑ j, w j ^ 2) :
    ∑ j, (w j / √(∑ k, w k ^ 2)) ^ 2 = 1 := by
  simp only [div_pow, Real.sq_sqrt hw.le]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hw.ne'

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter T} {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {d : T → ℕ} {u ρ : T → ℝ} {K : ℝ}

/-- The two tail rates for any family of independent standardized Gaussian
products. Arbitrary index filters allow uniformity over the rows. -/
theorem moderateTails_gaussianProduct {Z : (i : T) → Fin (d i) → Ω i → ℝ}
    {w : (i : T) → Fin (d i) → ℝ} (hu : Tendsto u l atTop)
    (hud : Tendsto (fun i ↦ u i / √(d i : ℝ)) l (𝓝 0))
    (hm : ∀ i j, AEMeasurable (Z i j) (μ i))
    (h : ∀ᶠ i in l, |ρ i| ≤ 1 ∧ iIndepFun (Z i) (μ i) ∧
      (∀ j, IdentDistrib (standardizedProduct (ρ i)) (Z i j) standardPair (μ i)) ∧
      0 < (∑ j, w i j ^ 2) ∧
      ∀ j, |w i j / √(∑ k, w i k ^ 2)| ≤ K / √(d i : ℝ)) :
    ModerateTails l μ (fun i ω ↦ ∑ j, w i j / √(∑ k, w i k ^ 2) * Z i j ω) u := by
  have ha : Tendsto (fun i ↦ u i * (K / √(d i : ℝ))) l (𝓝 0) := by
    have ht := hud.const_mul K
    rw [mul_zero] at ht
    exact ht.congr' (Filter.Eventually.of_forall fun i ↦ by ring)
  refine moderateTails_weighted (w := fun i j ↦ w i j / √(∑ k, w i k ^ 2))
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 56) hu ha hm ?_
  filter_upwards [h] with i hi
  obtain ⟨hr, hind, he, hw, hmax⟩ := hi
  have hb : CubicCgf standardPair (standardizedProduct (ρ i)) (1 / 4) 56 :=
    fun _ ht ↦ standardizedProduct_expansion hr ht
  exact ⟨hind, fun j ↦ hb.identDistrib (he j), sum_normalized_sq hw, hmax⟩

/-- Direct form on the product law of independent two-dimensional standard
Gaussian pairs. -/
theorem moderateTails_standardPair {w : (i : T) → Fin (d i) → ℝ}
    (hu : Tendsto u l atTop) (hud : Tendsto (fun i ↦ u i / √(d i : ℝ)) l (𝓝 0))
    (h : ∀ᶠ i in l, |ρ i| ≤ 1 ∧ 0 < (∑ j, w i j ^ 2) ∧
      ∀ j, |w i j / √(∑ k, w i k ^ 2)| ≤ K / √(d i : ℝ)) :
    ModerateTails l (fun i ↦ Measure.pi fun _ : Fin (d i) ↦ standardPair)
      (fun i z ↦ ∑ j, w i j / √(∑ k, w i k ^ 2) * standardizedProduct (ρ i) (z j)) u := by
  have hm (i : T) : Measurable (standardizedProduct (ρ i)) := by
    unfold standardizedProduct gaussianProduct
    fun_prop
  refine moderateTails_gaussianProduct (Ω := fun i ↦ Fin (d i) → ℝ × ℝ)
    (μ := fun i ↦ Measure.pi fun _ : Fin (d i) ↦ standardPair) (d := d)
    (Z := fun i j z ↦ standardizedProduct (ρ i) (z j))
    (ρ := ρ) (K := K) (w := w) hu hud (fun i j ↦
      ((hm i).comp (measurable_pi_apply j)).aemeasurable) ?_
  filter_upwards [h] with i hi
  refine ⟨hi.1, iIndepFun_pi (X := fun _ ↦ standardizedProduct (ρ i))
    (fun _ ↦ (hm i).aemeasurable), ?_, hi.2⟩
  intro j
  exact (HasLaw.id.identDistrib
    (measurePreserving_eval (fun _ : Fin (d i) ↦ standardPair) j).hasLaw).comp (hm i)

end ELU
