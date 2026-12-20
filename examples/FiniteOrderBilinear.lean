module

import ELU.Probability.FiniteOrderBilinear

/-!
A fourth-order interaction on a product of four arbitrary real laws.
The complete off-diagonal sum is exactly twelve on every outcome.
-/

open MeasureTheory ProbabilityTheory Filter Finset ELU.FiniteOrder

noncomputable section

private def parity (x : Fin 4 → ℝ) : ℝ :=
  ∏ i, if x i ≤ 0 then -1 else 1

private theorem parity_sq (x : Fin 4 → ℝ) : parity x ^ 2 = 1 := by
  rw [parity,← prod_pow]
  exact prod_eq_one fun i _ ↦ by split <;> norm_num

example (ν : Fin 4 → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    12 ≤ bilinearConstant * (√(cost (Measure.pi ν) (fun i x ↦ x i) 3 (fun _ ↦ parity)) *
      √(cost (Measure.pi ν) (fun i x ↦ x i) 3 (fun _ ↦ parity))) := by
  let W := fun (i : Fin 4) (x : Fin 4 → ℝ) ↦ x i
  have hw : ∀ i, Measurable (W i) := fun _ ↦ measurable_pi_apply _
  have hi : iIndepFun W (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hm : Measurable[info W univ] parity := by
    have ha i : Measurable[info W univ] (W i) := coordinate (mem_univ _)
    exact Finset.measurable_prod _ fun i _ ↦
      Measurable.ite (measurableSet_le (ha i) measurable_const) measurable_const measurable_const
  have hp : MemLp parity 2 (Measure.pi ν) := by
    refine MemLp.of_bound (hm.mono ((show Sample (Measure.pi ν) W from
      ⟨hw,hi⟩).le _) le_rfl).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs,parity_sq,one_pow]) zero_le_one
  have hf : LocalSum (Measure.pi ν) W 4 parity :=
    ⟨1,fun _ ↦ univ,fun _ ↦ parity,fun _ ↦ ⟨by simp,hm,hp⟩,by simp⟩
  have ht := finite_order_bilinear (K := fun _ _ ↦ 1) (F := fun _ ↦ parity)
    (G := fun _ ↦ parity) (m := 3) hw hi (by norm_num) (by simp) (by simp)
    (fun i ↦ by simp) (fun _ ↦ hf) (fun _ ↦ hf)
  simp only [one_mul,← sq,parity_sq,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,nsmul_eq_mul,integral_const,probReal_univ,one_smul] at ht
  norm_num at ht
  rw [← sq]
  exact ht

example {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : ι → Ω → E) (h : Sample μ W) (F G : ι → Ω → ℝ)
    (hf : ∀ i, LocalSum μ W 4 (F i)) (hg : ∀ i, LocalSum μ W 4 (G i)) :
    Bound μ (form (fun _ _ ↦ 0) F G)
      (bilinearConstant * (√(energy μ F) * √(energy μ G))) := by
  have hk : Weights (fun _ _ : ι ↦ (0 : ℝ)) 0 :=
    ⟨le_rfl,by simp,by simp,by simp,by simp⟩
  simpa [cost] using bilinear h hk hf hg
