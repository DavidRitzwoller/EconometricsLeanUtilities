module

import ELU.Probability.PermutationMoments
import ELU.Probability.FiniteSampling
import ELU.Probability.HalfMean
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# A two-position permutation and a Monte Carlo estimate

The two possible statistics are 2 and −2. The second moment is four.
-/

open MeasureTheory Finset ELU
open scoped ENNReal

variable [MeasurableSpace (Equiv.Perm (Fin 2))] [MeasurableSingletonClass (Equiv.Perm (Fin 2))]
    (ν : Measure (Equiv.Perm (Fin 2))) [IsProbabilityMeasure ν]

example :
    let ν : Measure (Equiv.Perm (Fin 2)) := Measure.uniformOfFinset univ
    let x := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1
    (∫ π, permLinear x x π ^ 2 ∂ν) = 4 := by
  intro ν x
  let _ : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self]
  have hu (π) : ν {π} = (Fintype.card (Equiv.Perm (Fin 2)) : ℝ≥0∞)⁻¹ := by simp [ν]
  have h : ∑ i, x i = 0 := by simp [x,Fin.sum_univ_two]
  have hb (i) : |x i| ≤ 1 := by unfold x; split <;> simp
  rw [(permLinear_moments x x le_rfl h h hb hu).2.1]
  norm_num [x,Fin.sum_univ_two]

example (f : Equiv.Perm (Fin 2) → ℝ) :
    (Measure.pi fun _ : Fin 10 ↦ ν) {P | 1 < |(∑ q, f (P q)) / 10 - ∫ π, f π ∂ν|} ≤
      ENNReal.ofReal ((∫ π, f π ^ 2 ∂ν) / 10) := by
  simpa using finite_draws_tail ν f (by decide : 0 < 10) (by norm_num : (0 : ℝ) < 1)

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (1 : ℝ) / (2 * 2) ≤ μ.real {w | (1 : ℝ) / 2 < (fun _ : Ω ↦ (1 : ℝ)) w} :=
  half_mean_lower (X := fun _ ↦ 1) measurable_const (memLp_const _) one_pos
    (by simp) (by norm_num) (by norm_num)
