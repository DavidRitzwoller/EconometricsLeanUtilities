/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.PredictableVariance

/-! # Weighted martingale isometry for a finite row

The test variable is known before all the selected increments. The identity
therefore applies at a random entry time by testing on each entry event.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u
variable {Ω : Type u} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}

/-- A bounded predictable multiplier can be pulled across a conditional
expectation in an integral. Both products are integrable. -/
theorem integral_predictable_mul {W Z : Ω → ℝ} {b : ℝ}
    (hg : G ≤ m) (hw : Measurable[G] W) (hb : ∀ᵐ w ∂μ, ‖W w‖ ≤ b)
    (hi : Integrable Z μ) :
    Integrable (W * Z) μ ∧ Integrable (W * μ[Z | G]) μ ∧
      (∫ w, W w * Z w ∂μ) = ∫ w, W w * μ[Z | G] w ∂μ := by
  have hm : AEStronglyMeasurable W μ := (hw.mono hg le_rfl).aestronglyMeasurable
  have hp : Integrable (W * Z) μ := hi.bdd_mul hm hb
  refine ⟨hp, integrable_condExp.bdd_mul hm hb, ?_⟩
  change (∫ w, (W * Z) w ∂μ) = ∫ w, (W * μ[Z | G]) w ∂μ
  rw [← integral_condExp hg, integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hp hi)]

/-- Weighted second moment on any deterministic subset of a martingale
difference row. The weight can depend on the history before the subset. -/
theorem martingale_weighted_isometry (h : PriorHistory X F) (hi : ∀ i, MemLp (X i) 2 μ)
    (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) (s : Finset (Fin n))
    {W : Ω → ℝ} {b : ℝ} (hm : Measurable W) (hw : ∀ i ∈ s, Measurable[F i] W)
    (hb : ∀ᵐ w ∂μ, ‖W w‖ ≤ b) :
    (∫ w, W w * (∑ i ∈ s, X i w)^2 ∂μ) =
      ∫ w, W w * (∑ i ∈ s, μ[X i ^ 2 | F i] w) ∂μ := by
  have hp (i j) : Integrable (fun w ↦ W w * (X i w * X j w)) μ :=
    ((hi i).integrable_mul (hi j)).bdd_mul hm.aestronglyMeasurable hb
  have cross (i j) (hj : j ∈ s) (hij : i < j) :
      (∫ w, W w * (X i w * X j w) ∂μ) = 0 := by
    have hu : Integrable ((W * X i) * X j) μ := by
      rw [mul_assoc]
      exact hp i j
    have he := condExp_mul_of_stronglyMeasurable_left
      ((hw j hj).mul (h.observed i j hij)).stronglyMeasurable hu ((hi j).integrable one_le_two)
    simp_rw [← mul_assoc]
    change (∫ w, ((W * X i) * X j) w ∂μ) = 0
    rw [← integral_condExp (h.le j), integral_congr_ae he]
    apply integral_eq_zero_of_ae
    filter_upwards [hz j] with w hw'
    rw [Pi.mul_apply, hw', mul_zero, Pi.zero_apply]
  have ht (i) (his : i ∈ s) := integral_predictable_mul (h.le i) (hw i his) hb
    (show Integrable (X i ^ 2) μ from (hi i).integrable_sq)
  simp only [sq (∑ i ∈ s, X i _), sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp i j,
    integral_finsetSum _ fun i his ↦ (show Integrable (fun w ↦ W w * μ[X i ^ 2 | F i] w) μ
      from (ht i his).2.1)]
  apply sum_congr rfl
  intro i his
  rw [integral_finsetSum _ (fun j _ ↦ hp i j), sum_eq_single_of_mem i his]
  · simpa only [Pi.pow_apply, ← sq] using (ht i his).2.2
  intro j hjs hji
  rcases lt_or_gt_of_ne hji with e | e
  · simp_rw [mul_comm (X i _)]
    exact cross j i his e
  · exact cross i j hjs e

/-- Integrated form of the conditional second-moment identity. Both the
tail square and the sum of predictable variances may be random. -/
theorem martingale_weighted_innovation (h : PriorHistory X F) (hi : ∀ i, MemLp (X i) 2 μ)
    (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) (s : Finset (Fin n))
    {W : Ω → ℝ} {b : ℝ} (hm : Measurable W) (hw : ∀ i ∈ s, Measurable[F i] W)
    (hb : ∀ᵐ w ∂μ, ‖W w‖ ≤ b) :
    let U := fun w ↦ W w * ((∑ i ∈ s, X i w)^2 - ∑ i ∈ s, μ[X i ^ 2 | F i] w)
    Integrable U μ ∧ (∫ w, U w ∂μ) = 0 := by
  have hi' : Integrable (fun w ↦ W w * (∑ i ∈ s, X i w)^2) μ :=
    (memLp_finsetSum s fun i _ ↦ hi i).integrable_sq.bdd_mul hm.aestronglyMeasurable hb
  have ha : Integrable (fun w ↦ ∑ i ∈ s, μ[X i ^ 2 | F i] w) μ :=
    integrable_finsetSum _ fun _ _ ↦ integrable_condExp
  have hj := ha.bdd_mul hm.aestronglyMeasurable hb
  dsimp only
  simp_rw [mul_sub]
  refine ⟨hi'.sub hj,?_⟩
  rw [integral_sub hi' hj, martingale_weighted_isometry h hi hz s hm hw hb, sub_self]

end ELU
