module

import ELU.Probability.ThirdEfronStein
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FunProp

open ELU MeasureTheory ProbabilityTheory Finset

-- The third interaction of three centered independent observations.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin 3 → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (hint : ∀ i, Integrable (X i) μ)
    (h2 : MemLp (fun ω ↦ ∏ i, X i ω) 2 μ) :
    (∫ ω, (∏ i, X i ω) ^ 2 ∂μ) ≤
      (∫ p, mixedResample X (fun x ↦ ∏ i, x i) [2,1,0] ∅ p ^ 2 ∂μ.prod μ) / 8 := by
  let f := fun x : Fin 3 → ℝ ↦ ∏ i, x i
  have hf : Measurable f := Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
  suffices H : (∫ ω, f (fun i ↦ X i ω) ^ 2 ∂μ) ≤
      (∑ j : Fin 3, ∑ k ∈ univ.filter (j < ·), ∑ l ∈ (univ.filter (j < ·)).filter (k < ·),
        ∫ p, mixedResample X f [l,k,j] ∅ p ^ 2 ∂μ.prod μ) / 8 by
    simpa [sum_filter, Fin.sum_univ_succ, f] using H
  apply efronStein_third_of_pairs hm hi hf h2 univ (by simp)
  intro j _ k _ hjk
  obtain ⟨i,_,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({j,k} : Finset (Fin 3)).card < univ.card by simp [hjk])
  simp only [mem_insert, mem_singleton, not_or] at hne
  have he : (univ : Finset (Fin 3)) = {i,j,k} :=
    (eq_of_subset_of_card_le (subset_univ _) (by simp [hne.1,hne.2,hjk])).symm
  let m := MeasurableSpace.comap (fun w ↦ (X j w,X k w)) inferInstance
  have hpair : Measurable[m] (fun w ↦ (X j w,X k w)) := measurable_iff_comap_le.mpr le_rfl
  refine ⟨m, ((hm j).prodMk (hm k)).comap_le, ?_, ?_⟩
  · intro a ha
    simp only [mem_univ, not_true_eq_false, false_or] at ha
    rcases ha with rfl | rfl
    · exact hpair.fst
    · exact hpair.snd
  have hi' : Measurable[MeasurableSpace.comap (X i) inferInstance] (X i) :=
    measurable_iff_comap_le.mpr le_rfl
  have hc := condExp_indep_eq (hm i).comap_le ((hm j).prodMk (hm k)).comap_le
    hi'.stronglyMeasurable
    (hi.indepFun_prodMk hm j k i (Ne.symm hne.1) (Ne.symm hne.2)).symm
  have e : (fun w ↦ f (fun a ↦ X a w)) = X i * (X j * X k) := by
    ext w
    unfold f
    rw [he]
    simp [hne.1,hne.2,hjk]
  rw [e]
  have hint' : Integrable (X i * (X j * X k)) μ := by
    rw [← e]
    exact h2.integrable one_le_two
  refine (condExp_mul_of_stronglyMeasurable_right
    (hpair.fst.mul hpair.snd).stronglyMeasurable hint' (hint i)).trans ?_
  filter_upwards [hc] with w hw
  exact (congrArg (· * (X j * X k) w) hw).trans (by simp [hz])
