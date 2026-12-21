/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Reduction
public import ELU.Probability.VarianceCompletion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Completing predictable variation with one independent fair sign -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} {G : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The remaining inequality for deterministic predictable variation. -/
def HaeuslerExact (Ω : Type*) [MeasurableSpace Ω] (C : ℝ) : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (_ : 0 < n)
    (X : Fin n → Ω → ℝ) (F : Fin n → MeasurableSpace Ω),
    (∀ i, Measurable (X i)) → PriorHistory X F → (∀ i, MemLp (X i ^ 2) 2 μ) →
    (∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) →
    ∀ v : ℝ, 0 < v → (∀ᵐ w ∂μ, predictableTotal μ X F w = v) → ∀ x : ℝ,
    |cdf (μ.map (fun w ↦ (∑ i, X i w) / Real.sqrt v)) x - cdf (gaussianReal 0 1) x| ^ 5 ≤
      C * incrementFourth μ X / v ^ 2

/-- Append a centered increment which exactly fills the gap, then transfer
the CDF estimate back to the original sum. -/
theorem haeusler_append {C : ℝ} (hc : 0 ≤ C) (hE : HaeuslerExact Ω C)
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}
    (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    {D : Ω → ℝ} (hl : G ≤ m) (hf : ∀ i, F i ≤ G)
    (ho : ∀ i, Measurable[G] (X i)) (hd : Measurable D) (hd4 : MemLp (D ^ 2) 2 μ)
    (hdz : μ[D | G] =ᵐ[μ] fun _ ↦ 0) {v : ℝ} (hv : 0 < v)
    (ht : ∀ᵐ w ∂μ, predictableTotal μ X F w + μ[D ^ 2 | G] w = v) (x : ℝ) :
    |cdf (μ.map (fun w ↦ (∑ i, X i w) / Real.sqrt v)) x - cdf (gaussianReal 0 1) x| ^ 5 ≤
      (3 ^ 5 * (C + 1)) * (incrementFourth μ X + ∫ w, (D w ^ 2) ^ 2 ∂μ) / v ^ 2 := by
  let Y : Fin (n+1) → Ω → ℝ := Fin.snoc X D
  let H : Fin (n+1) → MeasurableSpace Ω := Fin.snoc F G
  have ym (i) : Measurable (Y i) := by
    cases i using Fin.lastCases <;> simp [Y,hm,hd]
  have yh : PriorHistory Y H := by
    constructor
    · intro i
      cases i using Fin.lastCases <;> simp [H,hl,h.le]
    · intro i j hij
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp only [H,Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_le_castSucc_iff] at hij ⊢
      · exact le_rfl
      · exact (not_le_of_gt (Fin.castSucc_lt_last _) hij).elim
      · exact hf _
      · exact h.mono hij
    · intro i j hij
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp only [measurable_iff_comap_le,H,Y,Fin.snoc_last,Fin.snoc_castSucc,
          Fin.castSucc_lt_castSucc_iff] at hij ⊢
      · exact (lt_irrefl _ hij).elim
      · exact (not_lt_of_ge (Fin.le_last _) hij).elim
      · exact (ho _).comap_le
      · exact (h.observed _ _ hij).comap_le
  have y4 (i) : MemLp (Y i ^ 2) 2 μ := by
    cases i using Fin.lastCases <;> simp [Y,hd4,h4]
  have yz (i) : μ[Y i | H i] =ᵐ[μ] fun _ ↦ 0 := by
    cases i using Fin.lastCases <;> simp [Y,H,hz,hdz]
  have yt : ∀ᵐ w ∂μ, predictableTotal μ Y H w = v := by
    simpa only [predictableTotal,Fin.sum_univ_castSucc,Y,H,Fin.snoc_castSucc,Fin.snoc_last] using ht
  let S := fun w ↦ (∑ i, X i w) / Real.sqrt v
  let T := fun w ↦ (∑ i, Y i w) / Real.sqrt v
  have hs : Measurable S := (Finset.measurable_sum _ fun i _ ↦ hm i).div_const _
  have ht' : Measurable T := (Finset.measurable_sum _ fun i _ ↦ ym i).div_const _
  have he : (fun w ↦ ((S w - T w) ^ 2) ^ 2) = fun w ↦ (D w ^ 2) ^ 2 / v ^ 2 := by
    funext w
    simp only [T,S,Fin.sum_univ_castSucc,Y,Fin.snoc_castSucc,Fin.snoc_last,
      ← sub_div,sub_add_cancel_left,neg_sq,div_pow,Real.sq_sqrt hv.le]
  have hi : Integrable (fun w ↦ ((S w - T w) ^ 2) ^ 2) μ := by
    rw [he]
    exact hd4.integrable_sq.div_const _
  have hb : 0 ≤ incrementFourth μ X := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hd' : 0 ≤ ∫ w, (D w ^ 2) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [mul_assoc,mul_div_assoc]
  refine gaussian_transfer_fourth hs ht' hi ?_ ?_ x
  · rw [he,integral_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [hb,mul_nonneg hc (add_nonneg hb hd')]
  · intro t
    refine (hE μ (n+1) (Nat.succ_pos _) Y H ym yh y4 yz v hv yt t).trans ?_
    have e : incrementFourth μ Y = incrementFourth μ X + ∫ w, (D w ^ 2) ^ 2 ∂μ := by
      simp only [incrementFourth,Fin.sum_univ_castSucc,Y,Fin.snoc_castSucc,Fin.snoc_last]
    rw [e]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hb hd')) (sq_nonneg _)


/-- A bound for exact predictable variation on the enlarged space suffices
for bounded predictable variation on the original space. -/
theorem haeusler_bounded_of_exact {C : ℝ} (hc : 0 ≤ C) (he : HaeuslerExact (Ω × Bool) C) :
    HaeuslerBounded Ω (3 ^ 5 * (C + 1)) := by
  intro μ hμ n _ X F hm h h4 hz v hv ht x
  let ν := bernoulliMeasure true false (⟨1/2,by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)
  let ρ := μ.prod ν
  let g := fun w ↦ v - predictableTotal μ X F w
  let Y := fun i ↦ X i ∘ (@Prod.fst Ω Bool)
  let H := fun i ↦ (F i).comap (@Prod.fst Ω Bool)
  have mp : MeasurePreserving Prod.fst ρ μ := measurePreserving_fst
  have gm : Measurable g := measurable_const.sub (Finset.measurable_sum _ fun i _ ↦
    (stronglyMeasurable_condExp.mono (h.le i)).measurable)
  have gp : 0 ≤ᵐ[μ] g := ht.mono fun _ hw ↦ sub_nonneg.mpr hw
  have gi : MemLp g 2 μ := (memLp_const v).sub
    (memLp_finsetSum univ fun i _ ↦ (h4 i).condExp (m := F i) one_le_two)
  obtain ⟨dm,d4,dz,de,ds⟩ := gapStep_properties gm gp gi
  have ym (i) : Measurable (Y i) := (hm i).comp measurable_fst
  have hf (i) : H i ≤ m.comap Prod.fst := MeasurableSpace.comap_mono (h.le i)
  have yh : PriorHistory Y H := by
    refine ⟨fun i ↦ (hf i).trans measurable_fst.comap_le,
      fun _ _ hij ↦ MeasurableSpace.comap_mono (h.mono hij),?_⟩
    exact fun i j hij ↦ (h.observed i j hij).comp (measurable_iff_comap_le.mpr le_rfl)
  have y4 (i) : MemLp (Y i ^ 2) 2 ρ := (h4 i).comp_measurePreserving mp
  have lift (i) (f : Ω → ℝ) (hi : Integrable f μ) :
      ρ[f ∘ Prod.fst | H i] =ᵐ[ρ] μ[f | F i] ∘ Prod.fst :=
    condExp_first_history (h.le i) (hi.comp_fst ν) hi (by
      intro w
      simp only [integral_const,probReal_univ,one_smul])
  have yz (i) : ρ[Y i | H i] =ᵐ[ρ] fun _ ↦ 0 := by
    have hx : MemLp (X i) 2 μ :=
      (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
        ((h4 i).integrable one_le_two)
    exact (lift i _ (hx.integrable one_le_two)).trans (mp.quasiMeasurePreserving.ae (hz i))
  have yt : ∀ᵐ z ∂ρ, predictableTotal ρ Y H z + ρ[gapStep g ^ 2 | m.comap Prod.fst] z = v := by
    filter_upwards [de,ae_all_iff.mpr (fun i ↦ lift i _ ((h4 i).integrable one_le_two))]
      with z hd hy
    have e : predictableTotal ρ Y H z = predictableTotal μ X F z.1 :=
      sum_congr rfl fun i _ ↦ hy i
    rw [e,hd]
    exact add_sub_cancel _ _
  have Hx := haeusler_append hc he ym yh y4 yz measurable_fst.comap_le hf
    (fun i ↦ (hm i).comp (measurable_iff_comap_le.mpr le_rfl)) dm d4 dz hv yt x
  have hB : incrementFourth ρ Y = incrementFourth μ X := by
    apply sum_congr rfl
    intro i _
    simpa only [probReal_univ,one_smul,Y,Function.comp_apply,ρ] using
      (integral_fun_fst (μ := μ) (ν := ν) (fun w ↦ (X i w ^ 2) ^ 2))
  have hD : (∫ z, (gapStep g z ^ 2) ^ 2 ∂ρ) = ∫ w, g w ^ 2 ∂μ := by
    refine (integral_congr_ae (show (fun z ↦ (gapStep g z ^ 2) ^ 2) =ᵐ[ρ]
      fun z ↦ g z.1 ^ 2 from ds.mono fun _ e ↦ congrArg (· ^ 2) e)).trans ?_
    simpa only [probReal_univ,one_smul] using
      (integral_fun_fst (μ := μ) (ν := ν) (fun w ↦ g w ^ 2))
  let S := fun w ↦ (∑ i, X i w) / Real.sqrt v
  have hs : Measurable S := (Finset.measurable_sum _ fun i _ ↦ hm i).div_const _
  have heq : ρ.map (fun z ↦ (∑ i, Y i z) / Real.sqrt v) = μ.map S := by
    change ρ.map (S ∘ Prod.fst) = _
    rw [← Measure.map_map hs measurable_fst,mp.map_eq]
  rw [heq,hB,hD] at Hx
  exact Hx

/-- Reduction of the cited p = 2 inequality to exact predictable variation. -/
theorem haeusler_of_exact {C : ℝ} (hc : 0 ≤ C) (he : HaeuslerExact (Ω × Bool) C) :
    HaeuslerFourth Ω (3 ^ 5 * (2 * (3 ^ 5 * (C + 1)) + 366)) :=
  haeusler_of_bounded (by positivity) (haeusler_bounded_of_exact hc he)

universe u

/-- The same constant works before choosing the sample space, law or row. -/
theorem haeusler_uniform_of_exact
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerExact A C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerFourth A C := by
  obtain ⟨C,hc,h⟩ := he
  refine ⟨3 ^ 5 * (2 * (3 ^ 5 * (C + 1)) + 366), by positivity, ?_⟩
  intro A mA
  exact haeusler_of_exact hc (h (A × Bool))

end ELU
