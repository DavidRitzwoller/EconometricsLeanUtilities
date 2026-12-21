/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import ELU.Probability.SelectionVariance
import Mathlib.Tactic.Linarith

/-!
# Cost of switching between selection matrices
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped symmDiff
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

/-- The mean difference does not incur a multiplicative loss. -/
theorem mean_square_change (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ) ≤ 2 * (Var[X; μ] + Var[Y; μ]) + (μ[X] - μ[Y]) ^ 2 := by
  have hn := variance_nonneg (X + Y) μ
  rw [variance_add hx hy] at hn
  have ht := variance_eq_sub (hx.sub hy)
  rw [variance_sub hx hy, integral_sub' (hx.integrable one_le_two) (hy.integrable one_le_two)] at ht
  rw [show (X - Y) ^ 2 = fun ω ↦ (X ω - Y ω) ^ 2 from rfl] at ht
  linarith only [hn,ht]

variable [Fintype I] {U V : I → I → Set Ω}
  {A B : Ω → Matrix I I ℝ} {M : Matrix I I ℝ} {C D q H R : ℝ}

/-- The change variance uses the expected number of crossed entries.
Only the absolute probability bound is needed for the mean of the trace. -/
theorem SelectionMatrix.expected_cost (ha : SelectionMatrix A U) (hb : SelectionMatrix B V)
    (hm : EuclideanBound M C) (hs : M.IsHermitian) (hw : ∀ i, (∑ j, |M i j|) ≤ D)
    (hq : 0 ≤ q) (hp : ∀ i j, μ.real (U i j ∆ V i j) ≤ q)
    (hh : (∑ i, ∑ j, μ.real (U i j ∆ V i j)) ≤ H)
    (hu : Var[fun ω ↦ (A ω * M).trace; μ] ≤ R) (hv : Var[fun ω ↦ (B ω * M).trace; μ] ≤ R) :
    (∫ ω, quadraticCost (A ω - B ω) M ∂μ) ≤
      4 * R + (Fintype.card I * (D * q)) ^ 2 + 2 * C ^ 2 * H := by
  have hx := ha.choice.moments (μ := μ) (fun a ↦ (a * M).trace) 2 (by simp)
  have hy := hb.choice.moments (μ := μ) (fun a ↦ (a * M).trace) 2 (by simp)
  have ht := mean_square_change hx hy
  have he := pow_le_pow_left₀ (abs_nonneg _) (ha.trace_mean_change hb hs hw hq hp) 2
  rw [sq_abs] at he
  have hc := ha.choice.sub hb.choice
  have hi := (hc.moments (μ := μ) (fun a ↦ (a * M).trace ^ 2)).integrable
  have hj := (hc.moments (μ := μ) (fun a ↦ quadraticVariance a M)).integrable
  unfold quadraticCost
  rw [integral_add hi hj]
  refine add_le_add ?_ ((ha.expected_change hb hm).trans
    (mul_le_mul_of_nonneg_left hh (by positivity)))
  simp only [Matrix.sub_mul, trace_sub]
  linarith only [ht,he,hu,hv]

end ELU
