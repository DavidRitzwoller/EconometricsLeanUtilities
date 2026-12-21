/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.ActiveSum
public import ELU.Probability.FiniteOrder.PartitionReconstruction
public import ELU.Probability.FiniteOrder.LeaveOneOutExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite-order bilinear inequality

The universal constant depends only on the seven interpolation nodes.
The two arrays may share all their coordinates. They need neither
identical marginal laws nor moments of order higher than two.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {K : ι → ι → ℝ} {m : ℝ}

variable {F G : ι → Ω → ℝ}

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem mean_weight (hk : Weights K m) (F : ι → Ω → ℝ) (μ : Measure Ω) :
    (∑ i, ∑ j, |K i j| * mass μ (F i)) ≤ m * energy μ F := by
  rw [energy,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hk.row i) (mass_nn _ _)

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem mean_bound (hk : Weights K m) (hf : ∀ i, MemLp (F i) 2 μ) (hg : ∀ i, MemLp (G i) 2 μ) :
    Bound μ (form K F G) (√(m * energy μ F) * √(m * energy μ G)) :=
  (paired_bound hk (A := fun i _ ↦ F i) (B := fun j _ ↦ G j)
    (fun i _ ↦ hf i) (fun i _ ↦ hg i)).mono (root_mono (mean_weight hk F μ) (mean_weight hk G μ))

/-- One explicit absolute constant for functions of order at most four. -/
noncomputable def bilinearConstant := 4 * variation + 5

/-- Matrix version with zero diagonal. The order condition is imposed before
decomposition. No conditional moment estimates are assumed. -/
theorem bilinear (h : Sample μ W) (hk : Weights K m)
    (hf : ∀ i, LocalSum μ W 4 (F i)) (hg : ∀ i, LocalSum μ W 4 (G i)) :
    Bound μ (form K F G)
      (bilinearConstant * (√(cost μ W m F) * √(cost μ W m G))) := by
  obtain ⟨A,ha,ea,fa⟩ := leave_one_out h hf
  obtain ⟨B,hb,eb,fb⟩ := leave_one_out h hg
  have af : energy μ (total A) ≤ cost μ W m F :=
    ea.trans (le_add_of_nonneg_right (mul_nonneg hk.nonneg (energy_nn _ _)))
  have bg : energy μ (total B) ≤ cost μ W m G :=
    eb.trans (le_add_of_nonneg_right (mul_nonneg hk.nonneg (energy_nn _ _)))
  have mf : m * energy μ (omitted μ W F) ≤ cost μ W m F :=
    le_add_of_nonneg_left (energy_nn _ _)
  have mg : m * energy μ (omitted μ W G) ≤ cost μ W m G :=
    le_add_of_nonneg_left (energy_nn _ _)
  have hv : 0 ≤ variation := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₁ := (centered_bilinear h ha hb hk).mono
    (mul_le_mul_of_nonneg_left (root_mono af bg) (by positivity))
  have h₂ := (active_mixed h ha hk (omitted_lp hg)).mono
    (mul_le_mul_of_nonneg_left (root_mono af mg) (by norm_num))
  have h₃ := (active_mixed h hb hk (omitted_lp hf)).mono
    (mul_le_mul_of_nonneg_left (root_mono bg mf) (by norm_num))
  rw [form_symm hk,mul_comm (√(cost μ W m G))] at h₃
  have h₄ := (mean_bound hk (omitted_lp hf) (omitted_lp hg)).mono (root_mono mf mg)
  refine (((h₁.add h₂).add (h₃.add h₄)).mono ?_).congr ?_
  · unfold bilinearConstant
    exact le_of_eq (by ring)
  filter_upwards [ae_all_iff.mpr fa,ae_all_iff.mpr fb] with w hw hv'
  simp only [form,Pi.add_apply,hw,hv',mul_add,add_mul,sum_add_distrib]
  ring

/-- Replace the diagonal by zero. Its original values need no bound. -/
noncomputable def hollow (K : ι → ι → ℝ) (i j : ι) := if i = j then 0 else K i j

/-- Absolute first moment of an off-diagonal bilinear sum. Each input is
a finite sum of L² functions of at most four independent coordinates.
The constant is independent of the index set, laws, weights and row bound. -/
theorem finite_order_bilinear (hw : ∀ i, Measurable (W i)) (hi : iIndepFun W μ)
    (hm : 0 ≤ m) (hs : ∀ i j, i ≠ j → K i j = K j i)
    (hk : ∀ i j, i ≠ j → |K i j| ≤ 1) (hr : ∀ i, ∑ j ∈ univ.erase i, |K i j| ≤ m)
    (hf : ∀ i, LocalSum μ W 4 (F i)) (hg : ∀ i, LocalSum μ W 4 (G i)) :
    (∫ w, |∑ i, ∑ j ∈ univ.erase i, K i j * F i w * G j w| ∂μ) ≤
      bilinearConstant * (√(cost μ W m F) * √(cost μ W m G)) := by
  have h : Weights (hollow K) m := by
    refine ⟨hm,fun i ↦ by simp [hollow],fun i j ↦ ?_,fun i j ↦ ?_,fun i ↦ ?_⟩
    · by_cases e : i = j
      · rw [e]
      simp [hollow,e,Ne.symm e,hs i j e]
    · by_cases e : i = j
      · simp [hollow,e]
      simpa [hollow,e] using hk i j e
    rw [← add_sum_erase _ _ (mem_univ i),show hollow K i i = 0 by simp [hollow],abs_zero,zero_add]
    exact (sum_congr rfl fun j hj ↦ congrArg abs (ite_eq_right (mem_erase.mp hj).1.symm)).trans_le
      (hr i)
  have he : form (hollow K) F G =
      fun w ↦ ∑ i, ∑ j ∈ univ.erase i, K i j * F i w * G j w := by
    ext w
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_sum_erase _ _ (mem_univ i),h.diagonal,zero_mul,zero_mul,zero_add]
    exact sum_congr rfl fun j hj ↦ by simp [hollow,(mem_erase.mp hj).1.symm]
  have ht := (bilinear ⟨hw,hi⟩ h hf hg).2
  rw [he] at ht
  exact ht

end ELU.FiniteOrder
