module

import ELU.Probability.Convergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Positivity

/-!
# Examples for the varying-space convergence interface

The first example uses genuinely varying finite carriers. The second permits
arbitrary measurable random denominators and a deterministic scale tending to
zero. Neither example is a model of the Bilinear paper.
-/

open Filter MeasureTheory ELU
open scoped Topology

section VaryingFiniteSpaces

local instance (n : ℕ) : MeasurableSpace (Fin (n + 1)) := ⊤

-- The carrier has n+1 points; this diagnostic uses a Dirac probability at 0.
example : ArrayTendstoInProbabilityZero
    (fun n ↦ Measure.dirac (0 : Fin (n + 1)))
    (fun n _ ↦ 1 / ((n : ℝ) + 1)) := by
  exact array_tendsto_zero_const _ _ tendsto_one_div_add_atTop_nhds_zero_nat

end VaryingFiniteSpaces

-- A random scale can shrink like 1/(n+1), provided the remainder is smaller.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : (n : ℕ) → Ω n → ℝ) (hZ : ∀ n, AEMeasurable (Z n) (μ n)) :
    ArrayTendstoInProbabilityZero μ
      (fun n ω ↦ (1 / ((n : ℝ) + 1)) ^ 2 /
        ((1 / ((n : ℝ) + 1)) * (1 + |Z n ω|))) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := by
    intro n
    dsimp [a]
    positivity
  apply array_tendsto_zero_div_of_scaled_lower_bound μ
    (fun n _ ↦ a n ^ 2) (fun n ω ↦ a n * (1 + |Z n ω|)) a 1
  · intro n
    exact aemeasurable_const
  · intro n
    have hnorm : AEMeasurable (fun ω ↦ |Z n ω|) (μ n) := by
      simpa only [Real.norm_eq_abs] using (hZ n).norm
    exact aemeasurable_const.mul (aemeasurable_const.add hnorm)
  · exact ha
  · exact zero_lt_one
  · intro n
    filter_upwards [] with ω
    simp only [one_mul]
    exact le_mul_of_one_le_right (le_of_lt (ha n))
      (le_add_of_nonneg_right (abs_nonneg _))
  · have hsmall := array_tendsto_zero_const μ a tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [pow_two, mul_div_cancel_right₀ _ (ne_of_gt (ha _))] using hsmall

-- The bridge permits existing fixed-space convergence lemmas to be reused.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, AEMeasurable (X n) μ)
    (h : TendstoInMeasure μ X atTop (fun _ ↦ 0)) :
    ArrayTendstoInProbabilityZero (fun _ ↦ μ) X :=
  (array_tendsto_zero_iff_tendstoInMeasure μ X).mpr ⟨hX, h⟩

-- A fallback differs from the zero sequence only on a vanishing-probability event.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Y : (n : ℕ) → Ω n → ℝ) (hY : ∀ n, AEMeasurable (Y n) (μ n))
    (hbad : Tendsto (fun n ↦ μ n {ω | (0 : ℝ) ≠ Y n ω}) atTop (𝓝 0)) :
    ArrayTendstoInProbabilityZero μ Y :=
  array_tendsto_zero_of_rare_disagreement μ _ Y (array_tendsto_zero_zero μ) hY hbad
