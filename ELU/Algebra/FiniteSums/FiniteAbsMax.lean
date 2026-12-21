/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Weighted moments of the maximum absolute error over a finite block
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {I Ω : Type*} [Nonempty I]

/-- Largest absolute entry of a finite family. -/
noncomputable def finiteAbsMax (x : I → ℝ) : ℝ := ⨆ i, |x i|

omit [Nonempty I] in
theorem abs_le_finiteAbsMax [Finite I] (x : I → ℝ) (i : I) : |x i| ≤ finiteAbsMax x :=
  le_ciSup (f := fun i ↦ |x i|) (Set.finite_range _).bddAbove i

theorem finiteAbsMax_nonneg [Finite I] (x : I → ℝ) : 0 ≤ finiteAbsMax x :=
  (abs_nonneg _).trans (abs_le_finiteAbsMax x (Classical.arbitrary I))

theorem finiteAbsMax_pow_le_sum [Fintype I] (x : I → ℝ) (m : ℕ) :
    (finiteAbsMax x) ^ m ≤ ∑ i, |x i| ^ m := by
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |x i|)
  rw [finiteAbsMax, ← hi]
  exact single_le_sum (f := fun i ↦ |x i| ^ m) (fun _ _ ↦ by positivity) (mem_univ i)

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → I → ℝ} {W : Ω → ℝ}

theorem allMoments_finiteAbsMax [Finite I] (hx : ∀ i, AllMoments μ (fun ω ↦ X ω i)) :
    AllMoments μ (fun ω ↦ finiteAbsMax (X ω)) := by
  let := Fintype.ofFinite I
  have ht : AllMoments μ (fun ω ↦ ∑ i, |X ω i|) :=
    fun p hp ↦ memLp_finsetSum _ fun i _ ↦ (hx i).abs p hp
  apply ht.of_abs_le
  · exact (AEMeasurable.iSup (f := fun i ω ↦ |X ω i|)
      (fun i ↦ (hx i).abs.integrable.aemeasurable)).aestronglyMeasurable
  exact .of_forall fun ω ↦ by
    rw [abs_of_nonneg (finiteAbsMax_nonneg _)]
    simpa only [pow_one] using finiteAbsMax_pow_le_sum (X ω) 1

/-- Dependence between the weight and the coordinates is unrestricted. -/
theorem weighted_finiteAbsMax [Fintype I] [IsFiniteMeasure μ] (hw : AllMoments μ W)
    (hn : ∀ ω, 0 ≤ W ω) (hx : ∀ i, AllMoments μ (fun ω ↦ X ω i)) (m : ℕ)
    {r : ℝ} (hb : ∀ i, (∫ ω, W ω * |X ω i| ^ m ∂μ) ≤ r) :
    (∫ ω, W ω * (finiteAbsMax (X ω)) ^ m ∂μ) ≤ Fintype.card I * r := by
  have hi (i : I) : Integrable (fun ω ↦ W ω * |X ω i| ^ m) μ :=
    (hw.mul ((hx i).abs.pow m)).integrable
  calc
    _ ≤ ∫ ω, ∑ i, W ω * |X ω i| ^ m ∂μ := by
      refine integral_mono (hw.mul ((allMoments_finiteAbsMax hx).pow m)).integrable
        (integrable_finsetSum _ fun i _ ↦ hi i) fun ω ↦ ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (finiteAbsMax_pow_le_sum _ _) (hn ω)
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hi i)]
      simpa using sum_le_sum (s := univ) fun i _ ↦ hb i

end ELU
