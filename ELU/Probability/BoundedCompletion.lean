/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.VarianceCompletion
public import ELU.Probability.MartingaleTruncation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact predictable variation under a bound on the jumps

Append fresh fair signs one at a time, using at most the squared jump bound
at each step. The projection preserves the joint law of the original row.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u
variable {Ω : Type u} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    {F : Fin n → MeasurableSpace Ω} {v r : ℝ}

/-- A finite martingale difference row with an almost sure jump bound. -/
structure BoundedDifferences (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (r : ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  history : PriorHistory X F
  fourth : ∀ i, MemLp (X i ^ 2) 2 μ
  centered : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0
  bound : ∀ i, ∀ᵐ w ∂μ, |X i w| ≤ r

omit [IsProbabilityMeasure μ] in
/-- Adjoin one increment to a row, with an explicitly specified last history. -/
theorem boundedDifferences_snoc (row : BoundedDifferences μ X F r)
    {D : Ω → ℝ} (hl : G ≤ m) (hf : ∀ i, F i ≤ G)
    (ho : ∀ i, Measurable[G] (X i)) (hd : Measurable D) (hd4 : MemLp (D ^ 2) 2 μ)
    (hdz : μ[D | G] =ᵐ[μ] fun _ ↦ 0) (hdb : ∀ᵐ w ∂μ, |D w| ≤ r) :
    BoundedDifferences μ (n := n+1) (Fin.snoc X D) (Fin.snoc F G) r := by
  obtain ⟨hm,h,h4,hz,hb⟩ := row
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
  refine ⟨ym,yh,y4,yz,?_⟩
  intro i
  cases i using Fin.lastCases <;> simp [hb,hdb]

/-- Append one independent sign with variance capped at r², leaving the
original increments unchanged after pullback by the first projection. -/
theorem capped_sign_step (row : BoundedDifferences μ X F r) (hr : 0 ≤ r)
    (ht : ∀ᵐ w ∂μ, predictableTotal μ X F w ≤ v) :
    ∃ (ρ : Measure (Ω × Bool)) (_ : IsProbabilityMeasure ρ)
      (Z : Fin (n+1) → Ω × Bool → ℝ) (J : Fin (n+1) → MeasurableSpace (Ω × Bool)),
      MeasurePreserving Prod.fst ρ μ ∧ BoundedDifferences ρ Z J r ∧
      (∀ i : Fin n, Z i.castSucc = X i ∘ Prod.fst) ∧
      ∀ᵐ z ∂ρ, predictableTotal ρ Z J z = min v (predictableTotal μ X F z.1 + r ^ 2) := by
  obtain ⟨hm,h,h4,hz,hb⟩ := row
  let ν := bernoulliMeasure true false (⟨1/2,by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)
  let ρ := μ.prod ν
  let g := fun w ↦ min (r ^ 2) (v - predictableTotal μ X F w)
  let Y := fun i ↦ X i ∘ (@Prod.fst Ω Bool)
  let H := fun i ↦ (F i).comap (@Prod.fst Ω Bool)
  have mp : MeasurePreserving Prod.fst ρ μ := measurePreserving_fst
  have gm : Measurable g := measurable_const.min (measurable_const.sub
    (Finset.measurable_sum _ fun i _ ↦
    (stronglyMeasurable_condExp.mono (h.le i)).measurable))
  have gp : 0 ≤ᵐ[μ] g := ht.mono fun _ hw ↦ le_min (sq_nonneg _) (sub_nonneg.mpr hw)
  have gi : MemLp g 2 μ := MemLp.of_bound gm.aestronglyMeasurable (r ^ 2) (by
    filter_upwards [gp] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw]
    exact min_le_left _ _)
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
  have yb (i) : ∀ᵐ z ∂ρ, |Y i z| ≤ r := mp.quasiMeasurePreserving.ae (hb i)
  have db : ∀ᵐ z ∂ρ, |gapStep g z| ≤ r := by
    filter_upwards [ds] with z e
    have he : gapStep g z ^ 2 ≤ r ^ 2 := e.trans_le (min_le_left _ _)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have ext := boundedDifferences_snoc (show BoundedDifferences ρ Y H r from
    ⟨ym,yh,y4,yz,yb⟩) measurable_fst.comap_le hf
    (fun i ↦ (hm i).comp (measurable_iff_comap_le.mpr le_rfl)) dm d4 dz db
  refine ⟨ρ,inferInstance,_,_,mp,ext,fun i ↦ by simp [Y],?_⟩
  filter_upwards [de,ae_all_iff.mpr (fun i ↦ lift i _ ((h4 i).integrable one_le_two))]
    with z hd hy
  have e : predictableTotal ρ Y H z = predictableTotal μ X F z.1 :=
    sum_congr rfl fun i _ ↦ hy i
  simp only [predictableTotal,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  change predictableTotal ρ Y H z + _ = min v (predictableTotal μ X F z.1 + r ^ 2)
  rw [e,hd]
  simp only [Function.comp_apply,g,add_min,add_sub_cancel,min_comm]


/-- On a finite tower of fair-sign extensions the clock advances by r²
until it reaches the target. The first n entries retain their joint law. -/
theorem capped_sign_extension (row : BoundedDifferences μ X F r) (hr : 0 ≤ r)
    (ht : ∀ᵐ w ∂μ, predictableTotal μ X F w ≤ v) (k : ℕ) :
    ∃ (A : Type u) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
      (π : A → Ω) (Z : Fin (n+k) → A → ℝ) (J : Fin (n+k) → MeasurableSpace A),
      MeasurePreserving π ρ μ ∧ BoundedDifferences ρ Z J r ∧
      (∀ i : Fin n, Z (Fin.castAdd k i) = X i ∘ π) ∧
      ∀ᵐ z ∂ρ, predictableTotal ρ Z J z =
        min v (predictableTotal μ X F (π z) + k * r ^ 2) := by
  induction k with
  | zero =>
    refine ⟨Ω,m,μ,inferInstance,id,X,F,MeasurePreserving.id μ,row,fun _ ↦ rfl,?_⟩
    filter_upwards [ht] with w hw
    simp [min_eq_right hw]
  | succ k ih =>
    obtain ⟨A,mA,ρ,hρ,π,Z,J,mp,zr,initEq,clock⟩ := ih
    have zt : ∀ᵐ z ∂ρ, predictableTotal ρ Z J z ≤ v :=
      clock.mono fun _ hw ↦ hw.trans_le (min_le_left _ _)
    obtain ⟨τ,hτ,W,H,mf,wr,pre,step⟩ := capped_sign_step zr hr zt
    refine ⟨A × Bool,inferInstance,τ,hτ,π ∘ Prod.fst,W,H,mp.comp mf,wr,?_,?_⟩
    · intro i
      change W (Fin.castAdd k i).castSucc = _
      rw [pre,initEq]
      rfl
    · filter_upwards [step,mf.quasiMeasurePreserving.ae clock] with z hs he
      rw [hs,he,Nat.cast_succ,add_mul,one_mul,← add_assoc,
        add_comm (min _ _),add_min,add_comm (r ^ 2) v,add_comm (r ^ 2)]
      rw [← min_assoc,min_eq_left (le_add_of_nonneg_right (sq_nonneg _))]
      rfl

/-- A bounded-jump completion with a law-preserving projection. The mean
squared change of the sum equals the variance deficit, and the fourth
moment cost is bounded by the deficit times the squared jump bound. -/
theorem bounded_completion (row : BoundedDifferences μ X F r) (hr : 0 < r)
    (ht : ∀ᵐ w ∂μ, predictableTotal μ X F w ≤ v) :
    ∃ (A : Type u) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
      (π : A → Ω) (k : ℕ) (Z : Fin (n+k) → A → ℝ) (J : Fin (n+k) → MeasurableSpace A),
      MeasurePreserving π ρ μ ∧ BoundedDifferences ρ Z J r ∧
      (∀ i : Fin n, Z (Fin.castAdd k i) = X i ∘ π) ∧
      (∀ᵐ z ∂ρ, predictableTotal ρ Z J z = v) ∧
      (∫ z, ((∑ i, X i (π z)) - ∑ i, Z i z) ^ 2 ∂ρ) = v - incrementVariance μ X ∧
      incrementFourth ρ Z ≤ incrementFourth μ X + r ^ 2 * (v - incrementVariance μ X) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (v / r ^ 2)
  have hv := (div_lt_iff₀ (by positivity : 0 < r ^ 2)).mp hk
  obtain ⟨A,mA,ρ,hρ,π,Z,J,mp,zr,pre,clock⟩ := capped_sign_extension row hr.le ht k
  have exactClock : ∀ᵐ z ∂ρ, predictableTotal ρ Z J z = v := by
    have hp (i) : ∀ᵐ w ∂μ, 0 ≤ μ[X i ^ 2 | F i] w :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [clock,mp.quasiMeasurePreserving.ae (ae_all_iff.mpr hp)] with z he hp'
    have hq : 0 ≤ predictableTotal μ X F (π z) := sum_nonneg fun i _ ↦ hp' i
    exact he.trans (min_eq_left (by linarith only [hq,hv]))
  have ev : incrementVariance ρ Z = v := by
    have hh := integral_congr_ae exactClock
    unfold predictableTotal at hh
    rw [integral_finsetSum _ (fun i _ ↦ integrable_condExp),integral_const,probReal_univ,
      one_smul] at hh
    exact Eq.trans (sum_congr rfl fun i _ ↦ (integral_condExp (zr.history.le i)).symm) hh
  let D := fun i : Fin k ↦ Z (Fin.natAdd n i)
  have ei : (∑ i : Fin n, ∫ z, Z (Fin.castAdd k i) z ^ 2 ∂ρ) = incrementVariance μ X := by
    apply sum_congr rfl
    intro i _
    rw [pre]
    exact (integral_map mp.measurable.aemeasurable
      ((row.measurable i).pow_const 2).aestronglyMeasurable).symm.trans
        (by rw [mp.map_eq])
  have gap : incrementVariance ρ D = v - incrementVariance μ X := by
    unfold incrementVariance at ev
    rw [Fin.sum_univ_add,ei] at ev
    exact eq_sub_of_add_eq' ev
  refine ⟨A,mA,ρ,hρ,π,k,Z,J,mp,zr,pre,exactClock,?_,?_⟩
  · let H := fun i : Fin k ↦ J (Fin.natAdd n i)
    have dh : PriorHistory D H := by
      refine ⟨fun i ↦ zr.history.le _,fun i j hij ↦ zr.history.mono
        (Nat.add_le_add_left hij n),?_⟩
      exact fun i j hij ↦ zr.history.observed _ _ (Nat.add_lt_add_left hij n)
    have di (i) : MemLp (D i) 2 ρ :=
      (memLp_two_iff_integrable_sq (zr.measurable _).aestronglyMeasurable).mpr
        ((zr.fourth _).integrable one_le_two)
    refine Eq.trans ?_ ((martingale_sum_second dh di (fun _ ↦ zr.centered _)).trans gap)
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    simp only [Fin.sum_univ_add,pre,Function.comp_apply,sub_add_cancel_left,neg_sq,D]
  · have ef : (∑ i : Fin n, ∫ z, (Z (Fin.castAdd k i) z ^ 2) ^ 2 ∂ρ) =
        incrementFourth μ X := by
      apply sum_congr rfl
      intro i _
      rw [pre]
      exact (integral_map mp.measurable.aemeasurable
        (((row.measurable i).pow_const 2).pow_const 2).aestronglyMeasurable).symm.trans
          (by rw [mp.map_eq])
    rw [incrementFourth,Fin.sum_univ_add,ef,← gap,incrementVariance,mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun i _ ↦ ?_)
    let j := Fin.natAdd n i
    rw [← integral_const_mul]
    apply integral_mono_ae (zr.fourth j).integrable_sq
      (((zr.fourth j).integrable one_le_two).const_mul _)
    filter_upwards [zr.bound j] with z hz
    have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at h
    exact (sq _).trans_le (mul_le_mul_of_nonneg_right h (sq_nonneg _))

end ELU
