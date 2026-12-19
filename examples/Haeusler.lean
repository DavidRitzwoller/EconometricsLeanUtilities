module

import ELU.Literature.Haeusler.Reduction

open ELU MeasureTheory ProbabilityTheory

-- A nondegenerate row. The sole conditional variance hits the target exactly.
example :
    let μ := gaussianReal 0 1
    let X := fun _ : Fin 1 ↦ (id : ℝ → ℝ)
    let F := fun _ : Fin 1 ↦ (⊥ : MeasurableSpace ℝ)
    let U := varianceCrossed μ X F (incrementVariance μ X)
    incrementVariance μ X = 1 ∧
    (∫ w, ((∑ i, (U i).indicator (X i) w) ^ 2) ^ 2 ∂μ) ≤
      224 * predictableEnergy μ X F + 366 * incrementFourth μ X := by
  intro μ X F U
  have h : PriorHistory X F := ⟨fun _ ↦ bot_le,monotone_const,
    fun i j hij ↦ by omega⟩
  have hz (i) : μ[X i | F i] =ᵐ[μ] fun _ ↦ 0 := by
    simp [X,F,condExp_bot,μ,integral_id_gaussianReal]
  have h4 (i) : MemLp (X i ^ 2) 2 μ := by
    have hx : MemLp (id : ℝ → ℝ) (↑(4 : ℕ)) μ := memLp_id_gaussianReal' _ (by simp)
    change MemLp (fun w : ℝ ↦ w ^ 2) 2 μ
    refine (memLp_two_iff_integrable_sq (measurable_id'.pow_const 2).aestronglyMeasurable).mpr ?_
    simpa only [id_eq,Real.norm_eq_abs,show 4 = 2 * 2 by rfl,pow_mul,even_two.pow_abs] using
      hx.integrable_norm_pow'
  refine ⟨?_,(haeusler_stopping (fun _ ↦ measurable_id) h h4 hz).2.2⟩
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa [incrementVariance,X,μ,integral_id_gaussianReal] using hv

-- With a deterministic unit conditional second moment, the crossing index
-- is discarded for a smaller budget and retained at equality.
example :
    let μ := gaussianReal 0 1
    let X := fun _ : Fin 1 ↦ (fun _ : ℝ ↦ (1 : ℝ))
    let F := fun _ : Fin 1 ↦ (⊥ : MeasurableSpace ℝ)
    varianceCrossed μ X F 0 0 = Set.univ ∧ varianceCrossed μ X F 1 0 = ∅ := by
  intro μ X F
  have hu : Finset.Iic (0 : Fin 1) = {0} := by ext i; simp [Subsingleton.elim i 0]
  simp [varianceCrossed,hu,X,F,condExp_bot]
