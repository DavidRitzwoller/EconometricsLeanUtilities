/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.PartitionInterpolation
public import ELU.Probability.FiniteOrder.FixedPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reconstruction of the centered statistic

For each ordered pair expand both arrays by support. Apart from the
endpoints, at most six sites need the background color. The same
signed average recovers all four products.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : ι → Finset ι → Ω → ℝ} {K : ι → ι → ℝ} {m : ℝ}

/-- A component contributes to either the single or the double slice. -/
def Keep (χ : ι → Fin 3) (a b : Fin 3) (i j : ι) (s : Finset ι) :=
  OneSite χ a i s ∨ TwoSites χ a b i j s

omit mΩ [DecidableEq ι] in
open Classical in
theorem cut_apply (X : ι → Finset ι → Ω → ℝ) (χ : ι → Fin 3) {a b : Fin 3}
    (hb : b ≠ 2) {i j : ι} (hij : i ≠ j) (w : Ω) :
    cut X χ a b i j w = ∑ s, if Keep χ a b i j s then X i s w else 0 := by
  simp only [cut,single,double,select,Pi.add_apply,Finset.sum_apply,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases h : OneSite χ a i s
  · have he : ¬ TwoSites χ a b i j s :=
      fun e ↦ hb (e.2.1.symm.trans ((h.2 j e.2.2.1).resolve_left hij.symm))
    simp [Keep,h,he]
  simp [Keep,h,ite_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem keep_iff (χ : ι → Fin 3) (a b : Fin 3) (i j : ι) (s : Finset ι)
    (hj : χ j = b) :
    Keep χ a b i j s ↔ χ i = a ∧ ∀ l ∈ s, l = i ∨ l = j ∨ χ l = 2 := by
  constructor
  · rintro (h|h)
    · exact ⟨h.1,fun l hl ↦ (h.2 l hl).imp_right Or.inr⟩
    exact ⟨h.1,h.2.2.2⟩
  · rintro ⟨hi,h⟩
    by_cases he : j ∈ s
    · exact Or.inr ⟨hi,hj,he,h⟩
    exact Or.inl ⟨hi,fun l hl ↦ (h l hl).imp_right fun e ↦ e.resolve_left
      (fun eq ↦ he (eq ▸ hl))⟩

omit [Fintype ι] in
theorem keep_pair (χ : ι → Fin 3) (i j : ι) (s t : Finset ι) :
    Keep χ 0 1 i j s ∧ Keep χ 1 0 j i t ↔ Hit χ i j (((s ∪ t).erase i).erase j) := by
  by_cases hi : χ i = 0
  · by_cases hj : χ j = 1
    · rw [keep_iff _ _ _ _ _ _ hj,keep_iff _ _ _ _ _ _ hi]
      simp only [Hit,mem_erase,mem_union]
      grind
    simp [Keep,OneSite,TwoSites,Hit,hj]
  simp [Keep,OneSite,TwoSites,Hit,hi]

omit [IsProbabilityMeasure μ] in
open Classical in
theorem component_recovery (hx : Active μ W X) (hy : Active μ W Y)
    {i j : ι} (hij : i ≠ j) (s t : Finset ι) (w : Ω) :
    (∑ χ : ι → Fin 3, coefficient χ *
      ((if Keep χ 0 1 i j s then X i s w else 0) *
       (if Keep χ 1 0 j i t then Y j t w else 0))) = X i s w * Y j t w := by
  by_cases hs : X i s = 0
  · simp [hs]
  by_cases ht : Y j t = 0
  · simp [ht]
  let u := ((s ∪ t).erase i).erase j
  have hu : u.card ≤ 6 := by
    have hi := mem_union_left t (hx.site i s hs)
    have hj := mem_erase.mpr ⟨hij.symm,mem_union_right s (hy.site j t ht)⟩
    unfold u
    rw [card_erase_of_mem hj,card_erase_of_mem hi]
    have h := card_union_le s t
    have h₁ := hx.order i s hs
    have h₂ := hy.order j t ht
    omega
  have he := hit_coefficient (s := u) hij (by simp [u]) (by simp [u]) hu
  refine Eq.trans ?_ (show (∑ χ, if Hit χ i j u then coefficient χ else 0) *
    (X i s w * Y j t w) = _ by rw [he,one_mul])
  rw [sum_mul]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [show Hit χ i j u ↔ _ from (keep_pair χ i j s t).symm]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,zero_mul,mul_zero]

omit [IsProbabilityMeasure μ] in
theorem pair_recovery (hx : Active μ W X) (hy : Active μ W Y)
    {i j : ι} (hij : i ≠ j) (w : Ω) :
    (∑ χ : ι → Fin 3, coefficient χ * (cut X χ 0 1 i j w * cut Y χ 1 0 j i w)) =
      total X i w * total Y j w := by
  classical
  let A := fun χ s ↦ if Keep χ 0 1 i j s then X i s w else 0
  let B := fun χ t ↦ if Keep χ 1 0 j i t then Y j t w else 0
  simp_rw [cut_apply X _ (by decide : (1 : Fin 3) ≠ 2) hij,
    cut_apply Y _ (by decide : (0 : Fin 3) ≠ 2) hij.symm]
  change (∑ χ, coefficient χ * ((∑ s, A χ s) * ∑ t, B χ t)) = _
  simp only [total,Finset.sum_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ ↦ component_recovery hx hy hij s t w

omit [IsProbabilityMeasure μ] in
/-- One signed average recovers the full centered sum, pointwise. -/
theorem partition_recovery (hx : Active μ W X) (hy : Active μ W Y) (hk : Weights K m)
    (w : Ω) :
    (∑ χ : ι → Fin 3, coefficient χ * paired K (cut X χ 0 1) (cut Y χ 1 0) w) =
      form K (total X) (total Y) w := by
  simp only [form,paired,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij,hk.diagonal]
  rw [mul_assoc,← pair_recovery hx hy hij,mul_sum]
  exact sum_congr rfl fun χ _ ↦ by ring

/-- Uniform absolute-moment bound for the centered terms. -/
theorem centered_bilinear (h : Sample μ W) (hx : Active μ W X) (hy : Active μ W Y)
    (hk : Weights K m) :
    Bound μ (form K (total X) (total Y))
      (4 * variation * (√(energy μ (total X)) * √(energy μ (total Y)))) := by
  have ht := Bound.sum univ fun χ _ ↦ (fixed_partition h hx hy hk χ).smul (coefficient χ)
  rw [← sum_mul] at ht
  refine (ht.mono ?_).congr (Eventually.of_forall (partition_recovery hx hy hk))
  exact (mul_le_mul_of_nonneg_right coefficient_bound (by positivity)).trans_eq (by ring)

end ELU.FiniteOrder
