/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.FiniteAbsMax
import Mathlib.Tactic.FieldSimp

/-!
# Keeping increments inside a closed symmetric interval
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℝ}

/-- Keep a boundary value. Larger increments are replaced by zero. -/
noncomputable def clipIncrement (r x : ℝ) : ℝ := if |x| ≤ r then x else 0

theorem measurable_clipIncrement (r : ℝ) : Measurable (clipIncrement r) :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
    measurable_id measurable_const

theorem abs_clipIncrement (r x : ℝ) : |clipIncrement r x| ≤ |x| := by
  unfold clipIncrement
  split <;> simp

theorem abs_clipIncrement_le (hr : 0 ≤ r) (x : ℝ) : |clipIncrement r x| ≤ r := by
  unfold clipIncrement
  split <;> simp_all

theorem AllMoments.clip {X : Ω → ℝ} (h : AllMoments μ X) (r : ℝ) :
    AllMoments μ (fun ω ↦ clipIncrement r (X ω)) :=
  h.abs.of_abs_le ((measurable_clipIncrement r).comp_aemeasurable
    h.integrable.aemeasurable).aestronglyMeasurable
    (.of_forall fun ω ↦ abs_clipIncrement r (X ω))

/-- A bounded difference supported on an exceedance is dominated by
any power of the relative maximum. -/
theorem clipping_power_bound [Finite I] [Nonempty I] (hr : 0 < r)
    (x : I → ℝ) (q : ℕ) {a : ℝ} (ha : |a| ≤ 1) (hz : (∀ i, |x i| ≤ r) → a = 0) :
    |a| ≤ (finiteAbsMax x) ^ q / r ^ q := by
  by_cases h : ∀ i, |x i| ≤ r
  · rw [hz h, abs_zero]
    exact div_nonneg (pow_nonneg (finiteAbsMax_nonneg x) _) (by positivity)
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ha.trans ((one_le_div (by positivity : 0 < r ^ q)).mpr ?_)
  exact pow_le_pow_left₀ hr.le (hi.le.trans (abs_le_finiteAbsMax x i)) _

/-- No independence is imposed on the weight. The error can be signed. -/
theorem integral_clipping_bound [Fintype I] [Nonempty I] [IsFiniteMeasure μ]
    {W D : Ω → ℝ} {X : Ω → I → ℝ} {B : ℝ} (hr : 0 < r)
    (hw : AllMoments μ W) (hx : ∀ i, AllMoments μ (fun ω ↦ X ω i))
    (hi : Integrable (fun ω ↦ W ω * D ω) μ) (hd : ∀ ω, |D ω| ≤ 1)
    (hz : ∀ ω, (∀ i, |X ω i| ≤ r) → D ω = 0)
    (q : ℕ) (hb : ∀ i, (∫ ω, |W ω| * |X ω i| ^ q ∂μ) ≤ B) :
    |∫ ω, W ω * D ω ∂μ| ≤ Fintype.card I * B / r ^ q := by
  have ht := weighted_finiteAbsMax hw.abs (fun ω ↦ abs_nonneg _) hx q hb
  refine (abs_integral_le_integral_abs).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ r ^ q))
  rw [← integral_div]
  refine integral_mono hi.abs
    ((hw.abs.mul ((allMoments_finiteAbsMax hx).pow q)).integrable.div_const _) fun ω ↦ ?_
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (clipping_power_bound hr _ q (hd ω) (hz ω)) (abs_nonneg _)

end ELU
