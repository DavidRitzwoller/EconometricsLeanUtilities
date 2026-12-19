/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.PredictableVariance
public import ELU.Probability.ConditionalApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-moment martingale normal approximation

Theorem 1.1 in Mourrat (2013), attributed there to Haeusler (1988),
specialized to p = 2. The quantitative inequality is an explicit premise.
The constant below is the fifth power of the usual constant.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}

/-- The open quantitative input on a given sample space. Quantification
over the law and row length keeps C uniform, including across sections.
The squared increments belong to L². The power form removes the fifth root. -/
def HaeuslerFourth (Ω : Type*) [MeasurableSpace Ω] (C : ℝ) : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (_ : 0 < n)
    (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → (∀ i, MemLp (X i ^ 2) 2 μ) →
    (∀ i, μ[X i | incrementPast X i] =ᵐ[μ] fun _ ↦ 0) →
    0 < incrementVariance μ X → ∀ x : ℝ,
    |cdf (μ.map (fun w ↦ (∑ j, X j w) / Real.sqrt (incrementVariance μ X))) x -
      cdf (gaussianReal 0 1) x| ^ 5 ≤
      C * (incrementFourth μ X + predictableEnergy μ X (incrementPast X)) /
        incrementVariance μ X ^ 2

/-- A row centered in a larger observed history suffices. The constants
seven and three account for changing the predictable variance. -/
theorem haeusler_of_history {C : ℝ} (e : HaeuslerFourth Ω C) (hc : 0 ≤ C)
    (hn : 0 < n) (hm : ∀ i, Measurable (X i)) (h4 : ∀ i, MemLp (X i ^ 2) 2 μ)
    (hf : PriorHistory X F) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    (hv : 0 < incrementVariance μ X) (x : ℝ) :
    |cdf (μ.map (fun w ↦ (∑ j, X j w) / Real.sqrt (incrementVariance μ X))) x -
      cdf (gaussianReal 0 1) x| ^ 5 ≤
      C * (7 * incrementFourth μ X + 3 * predictableEnergy μ X F) /
        incrementVariance μ X ^ 2 := by
  refine (e μ n hn X hm h4 (incrementPast_center hf hz) hv x).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [predictableEnergy_compare hf (incrementPast_history hm) h4]

/-- Remove the random normalization in the event by shifting its threshold. -/
theorem haeusler_at_scale {C : ℝ} (e : HaeuslerFourth Ω C) (hc : 0 ≤ C)
    (hn : 0 < n) (hm : ∀ i, Measurable (X i)) (h4 : ∀ i, MemLp (X i ^ 2) 2 μ)
    (hf : PriorHistory X F) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    (hv : 0 < incrementVariance μ X) (x : ℝ) :
    |cdf (μ.map (fun w ↦ ∑ j, X j w)) x -
      cdf (gaussianReal 0 1) (x / Real.sqrt (incrementVariance μ X))| ^ 5 ≤
      C * (7 * incrementFourth μ X + 3 * predictableEnergy μ X F) /
        incrementVariance μ X ^ 2 := by
  let S := fun w ↦ ∑ j, X j w
  have hs : Measurable S := Finset.measurable_sum _ fun i _ ↦ hm i
  let a := Real.sqrt (incrementVariance μ X)
  have ha : 0 < a := Real.sqrt_pos.mpr hv
  have he : cdf (μ.map S) x = cdf (μ.map (fun w ↦ S w / a)) (x / a) := by
    rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,
      Measure.map_apply hs measurableSet_Iic,
      Measure.map_apply (hs.div_const a) measurableSet_Iic]
    congr 2
    ext w
    exact (div_le_div_iff_of_pos_right ha).symm
  exact he.symm ▸ haeusler_of_history e hc hn hm h4 hf hz hv (x / a)

end ELU
