module

import ELU.Literature.Haeusler.Barrier
import ELU.Literature.Haeusler.Truncation

open ELU MeasureTheory ProbabilityTheory

-- A nondegenerate row. The sole conditional variance hits the target exactly.
example {U₀ L M : ℝ × ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K) (b : VarianceBarrier U₀ L M K) :
    let μ := gaussianReal 0 1
    let X := fun _ : Fin 1 ↦ (id : ℝ → ℝ)
    let F := fun _ : Fin 1 ↦ (⊥ : MeasurableSpace ℝ)
    let U := varianceCrossed μ X F (incrementVariance μ X)
    incrementVariance μ X = 1 ∧
    (∀ᵐ w ∂μ, |recenteredCut μ (F 0) (1/2) (X 0) w| ≤ 1) ∧
    (∫ w, U₀ ((∑ i, X i w),0) ∂μ) ≤ U₀ (0,1) + 2*K*incrementFourth μ X ∧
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
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  have hs : (∫ w, w ^ 2 ∂μ) = 1 := by simpa [μ,integral_id_gaussianReal] using hv
  have hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = 1 := by
    simp [predictableTotal,X,F,condExp_bot,hs]
  exact ⟨by simpa [incrementVariance,X] using hs,
    by simpa only [show (2 : ℝ) * (1/2) = 1 by norm_num] using
      (martingale_recenteredCut (r := 1/2) (by norm_num)
        (fun _ ↦ measurable_id) h h4 hz).2.2.1 0,
    varianceBarrier_expectation hk b (fun _ ↦ measurable_id) h h4 hz hq,
    (haeusler_stopping (fun _ ↦ measurable_id) h h4 hz).2.2⟩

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

-- A stopped row may be zero. The new sign alone fills a gap of four.
example :
    let ν := bernoulliMeasure true false (⟨1/2,by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)
    let ρ := (gaussianReal 0 1).prod ν
    let D := gapStep (fun _ : ℝ ↦ (4 : ℝ))
    ρ[D | (inferInstance : MeasurableSpace ℝ).comap Prod.fst] =ᵐ[ρ] (fun _ ↦ 0) ∧
    (∫ z, (D z ^ 2) ^ 2 ∂ρ) = 16 := by
  intro ν ρ D
  have hp := gapStep_properties (μ := gaussianReal 0 1) (g := fun _ ↦ (4 : ℝ))
    measurable_const (Filter.Eventually.of_forall fun _ ↦ by norm_num) (memLp_const _)
  refine ⟨hp.2.2.1,?_⟩
  have he : (fun z ↦ (D z ^ 2) ^ 2) =ᵐ[ρ] (fun _ ↦ (16 : ℝ)) := by
    filter_upwards [hp.2.2.2.2] with z hz
    change D z ^ 2 = 4 at hz
    rw [hz]
    norm_num
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

-- Two full steps, one partial step, then zero.
example : signVariance 2 5 0 = 2 ∧ signVariance 2 5 1 = 2 ∧
    signVariance 2 5 2 = 1 ∧ signVariance 2 5 3 = 0 ∧
    (∑ j ∈ Finset.range 4, signVariance 2 5 j ^ 2) ≤ 10 := by
  have h := (signVariance_bounds (b := 2) (g := 5) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).2.2
  refine ⟨?_,?_,?_,?_,by norm_num at h; exact h⟩ <;> norm_num [signVariance,max_def]
