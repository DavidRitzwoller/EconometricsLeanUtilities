module

import ELU.Probability.QuadraticTail
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory

-- The two ordered off-diagonal entries give 2 X₀ X₁, of variance 4 v².
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin 2 → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    (v : ℝ) (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v) :
    variance (fun ω ↦ quadraticValue (fun i j ↦ if i = j then 0 else 1)
      (fun i ↦ X i ω)) μ = 4 * v ^ 2 := by
  have h := (quadraticValue_moments hm hi hz h4 hv
    (fun i j ↦ if i = j then 0 else 1) (by intro i j; simp [eq_comm])).2.2
  rw [h]
  norm_num [Fin.sum_univ_two]
  ring

-- A symmetric off-diagonal form with row sum one and squared Frobenius norm two.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin 2 → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    (v : ℝ) (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v) (t : ℝ) :
    μ {w | t < |2 * X 0 w * X 1 w|} ≤
      ENNReal.ofReal (2 * Real.exp (4 * (1 / 32 : ℝ) ^ 2 * 2 - 1 / 32 * t)) := by
  have h := quadraticValue_exp_tail hm hi zero_lt_one hb hz hv
    (fun i j ↦ if i = j then 0 else 1) (by intro i j; simp [eq_comm])
    (by norm_num : (0 : ℝ) < 1 / 32) (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]) t
  simpa only [quadraticValue,Fin.sum_univ_two,show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide,ite_true,ite_false,zero_mul,one_mul,add_zero,zero_add,
    mul_zero,sub_zero,zero_pow two_ne_zero,one_pow,mul_one,one_add_one_eq_two,
    show ∀ a b : ℝ, a * b + b * a = 2 * a * b from fun a b ↦ by ring] using h
