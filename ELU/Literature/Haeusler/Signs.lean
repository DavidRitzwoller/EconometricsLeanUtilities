/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Truncation
public import ELU.Probability.BoundedCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Haeusler (1988), equations (2.5)–(2.8)

The completed row has exact predictable variation and the same jump bound.
In the original units the added variance costs at most 8 d³ v in expectation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u

/-- Approximation for the completed row at the balanced scale β = d². -/
def HaeuslerJumps (Ω : Type*) [MeasurableSpace Ω] (K : ℝ) : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (_ : 0 < n)
    (X : Fin n → Ω → ℝ) (F : Fin n → MeasurableSpace Ω),
    ∀ v d : ℝ, 0 < v → 0 < d → d < 1 →
    BoundedDifferences μ X F (d * Real.sqrt v) →
    (∀ᵐ w ∂μ, predictableTotal μ X F w = v) →
    incrementFourth μ X ≤ 24 * d ^ 5 * v ^ 2 → ∀ x : ℝ,
    |cdf (μ.map (fun w ↦ (∑ i, X i w) / Real.sqrt v)) x -
      cdf (gaussianReal 0 1) x| ≤ K*d

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Return from the completed row to the recentered sum. Only one transfer
is needed regardless of the number of signs used. -/
theorem haeusler_blocks_of_jumps {K : ℝ} (hk : 0 ≤ K)
    (hj : ∀ (A : Type u) [MeasurableSpace A], HaeuslerJumps A K) :
    HaeuslerBlocks Ω ((K + 9) ^ 4) := by
  intro μ hμ n hn X F hm h h4 hz v d hv hd hd1 hcap ht hgap hcost
  let r := d * Real.sqrt v
  have hr : 0 < r := by unfold r; positivity
  have row : BoundedDifferences μ X F r := ⟨hm,h,h4,hz,hcap⟩
  obtain ⟨A,mA,ρ,hρ,π,k,Z,J,mp,zr,_,exactClock,err,cost⟩ := bounded_completion row hr ht
  have hz4 : incrementFourth ρ Z ≤ 24 * d ^ 5 * v ^ 2 := by
    have H := mul_le_mul_of_nonneg_left hgap (sq_nonneg r)
    have e : r ^ 2 = d ^ 2 * v := by unfold r; rw [mul_pow,Real.sq_sqrt hv.le]
    rw [e] at H cost
    linarith only [H,cost,hcost]
  let S := fun w ↦ (∑ i, X i w) / Real.sqrt v
  let T := fun z ↦ (∑ i, Z i z) / Real.sqrt v
  have sm : Measurable S := (Finset.measurable_sum _ fun i _ ↦ hm i).div_const _
  have tm : Measurable T := (Finset.measurable_sum _ fun i _ ↦ zr.measurable i).div_const _
  have eq : ρ.map (S ∘ π) = μ.map S := by rw [← Measure.map_map sm mp.measurable,mp.map_eq]
  have sl : MemLp S 2 μ := by
    have hi : MemLp (fun w ↦ ∑ i, X i w) 2 μ := memLp_finsetSum univ fun i _ ↦
      (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr ((h4 i).integrable one_le_two)
    simp only [S,div_eq_mul_inv]
    exact hi.mul_const _
  have tl : MemLp T 2 ρ := by
    have hi : MemLp (fun z ↦ ∑ i, Z i z) 2 ρ := memLp_finsetSum univ fun i _ ↦
      (memLp_two_iff_integrable_sq (zr.measurable i).aestronglyMeasurable).mpr
        ((zr.fourth i).integrable one_le_two)
    simp only [T,div_eq_mul_inv]
    exact hi.mul_const _
  have em : (∫ z, ((S ∘ π) z - T z) ^ 2 ∂ρ) ≤ 8 * d ^ 3 := by
    simp only [S,T,Function.comp_apply,← sub_div,div_pow,Real.sq_sqrt hv.le]
    rw [integral_div,err,div_le_iff₀ hv]
    exact hgap
  have bound := hj A ρ (n+k) (by omega) Z J v d hv hd hd1 zr exactClock hz4
  let E := fun x ↦ |cdf (μ.map S) x - cdf (gaussianReal 0 1) x|
  have hu : (⨆ x, E x) ≤ (K + 9)*d := by
    apply ciSup_le
    intro x
    have hw := gaussian_transfer_second (sm.comp mp.measurable) tm
      (((sl.comp_measurePreserving mp).sub tl).integrable_sq) hd em bound x
    rw [eq] at hw
    exact hw.trans_eq (by ring)
  have hp : 0 ≤ ⨆ x, E x := (abs_nonneg _).trans
    (le_ciSup (f := E) ⟨1,by rintro _ ⟨x,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ 0)
  refine (pow_le_pow_left₀ hp hu 4).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (pow_nonneg hp 3) hd.le)) (by positivity)

/-- The bounded-jump input is uniform across the finite product extensions. -/
theorem haeusler_of_jumps {K : ℝ} (hk : 0 ≤ K)
    (hj : ∀ (A : Type u) [MeasurableSpace A], HaeuslerJumps A K) :
    HaeuslerFourth Ω (3 ^ 5 * (2 * (3 ^ 5 * ((2*(K+9)^4 + 7) ^ 5 + 1)) + 366)) :=
  haeusler_of_blocks (by positivity) (haeusler_blocks_of_jumps hk hj)

end ELU
