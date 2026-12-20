module

import ELU.Probability.FirstOrderVariance

/-!
When each row equals its own score, the form pairs squared scores.
The score and its row can be perfectly dependent.
-/

open MeasureTheory ProbabilityTheory Finset ELU.FiniteOrder

example {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ι → Ω → E} (h : Sample μ W)
    {K : ι → ι → ℝ} {m B T : ℝ} (hk : Weights K m) (hm : 1 ≤ m)
    {V : ι → Ω → ℝ} (hv : ∀ i, Site μ W i B (V i)) (ht : ∀ i, mass μ (V i) ≤ T) :
    Var[form K (fun i ↦ V i * V i) (fun i ↦ V i * V i); μ] ≤
      17408 * B ^ 4 * ((m * T + m ^ 2 * B ^ 2) * energy μ V) := by
  classical
  let A := fun i r ↦ if i = r then V r else 0
  have hu i r : Site μ W r B (A i r) := by
    by_cases e : i = r
    · simpa only [A, ite_eq_left e] using hv r
    rw [show A i r = 0 from ite_eq_right e]
    refine ⟨measurable_const, by simp, ?_⟩
    filter_upwards [(hv r).bound] with w hw
    simpa using (abs_nonneg _).trans hw
  have e i : ∑ r, A i r = V i := by simp [A]
  have ht' i : mass μ (∑ r, A i r) ≤ T := by rw [e]; exact ht i
  have er i : rowSum 0 (A i) = V i := by
    rw [rowSum, e]
    exact zero_add _
  simpa only [er, zero_pow (by decide : 4 ≠ 0), sum_const_zero, mul_zero, zero_add] using
    first_order_variance h hk hm hv (fun _ ↦ 0) hu ht'
