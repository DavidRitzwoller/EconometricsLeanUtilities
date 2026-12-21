/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrderBilinear
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Variance by distinguished coordinates

For a sum of functions of order at most four, discard each summand's
projection onto the other coordinates. Each remaining orthogonal
component occurs at most four times.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

variable {X Y : Ω → ℝ} {d : ℕ}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem LocalSum.single {s : Finset ι} (hs : s.card ≤ d) (hm : Measurable[info W s] X)
    (hx : MemLp X 2 μ) : LocalSum μ W d X :=
  ⟨1, fun _ ↦ s, fun _ ↦ X, fun _ ↦ ⟨hs, hm, hx⟩, by simp⟩

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem LocalSum.add (hx : LocalSum μ W d X) (hy : LocalSum μ W d Y) :
    LocalSum μ W d (X + Y) := by
  obtain ⟨a, S, A, hA, eA⟩ := hx
  obtain ⟨b, T, B, hB, eB⟩ := hy
  refine ⟨a + b, Fin.append S T, Fin.append A B, ?_, ?_⟩
  · exact Fin.addCases (fun i ↦ by rw [Fin.append_left, Fin.append_left]; exact hA i)
      (fun i ↦ by rw [Fin.append_right, Fin.append_right]; exact hB i)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact eA.add eB

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem LocalSum.sum {α : Type*} {s : Finset α} {f : α → Ω → ℝ}
    (hf : ∀ i ∈ s, LocalSum μ W d (f i)) : LocalSum μ W d (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ ↦ LocalSum.add)
    (LocalSum.single (s := ∅) (by simp) measurable_const MemLp.zero) hf

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem LocalSum.scale (hx : LocalSum μ W d X) (a : ℝ) : LocalSum μ W d (a • X) := by
  obtain ⟨n, S, A, hA, eA⟩ := hx
  refine ⟨n, S, fun i ↦ a • A i, fun i ↦ ⟨(hA i).1, (hA i).2.1.const_smul a,
    (hA i).2.2.const_smul a⟩, ?_⟩
  rw [← Finset.smul_sum]
  exact eA.const_smul a

/-- Forgetting a coordinate does not increase treatment order. -/
theorem LocalSum.project (h : Sample μ W) (hx : LocalSum μ W d X) (i : ι) :
    LocalSum μ W d μ[X | others W i] := by
  obtain ⟨n, S, A, hA, eA⟩ := hx
  refine ⟨n, fun j ↦ (S j).erase i, fun j ↦ μ[A j | info W ((S j).erase i)], fun j ↦
    ⟨(card_le_card (erase_subset _ _)).trans (hA j).1, stronglyMeasurable_condExp.measurable,
      (hA j).2.2.condExp one_le_two⟩, ?_⟩
  have hi j := (hA j).2.2.integrable one_le_two
  refine (condExp_congr_ae eA).trans ((condExp_finsetSum (fun j _ ↦ hi j) _).trans ?_)
  filter_upwards [ae_all_iff.mpr fun j ↦ h.erase i (hA j).2.1 (hi j)] with w hw
  rw [Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun j _ ↦ hw j

omit [IsProbabilityMeasure μ] in
theorem mass_add_bound (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    mass μ (X + Y) ≤ 2 * (mass μ X + mass μ Y) := by
  unfold mass
  rw [← integral_add hx.integrable_sq hy.integrable_sq, ← integral_const_mul]
  refine integral_mono (hx.add hy).integrable_sq
    ((hx.integrable_sq.add hy.integrable_sq).const_mul 2) fun w ↦ ?_
  rw [Pi.add_apply]
  nlinarith only [sq_nonneg (X w - Y w)]

theorem variance_shift_le (hx : MemLp X 2 μ) (a : ℝ) :
    Var[X; μ] ≤ mass μ (X - fun _ ↦ a) := by
  have he : (∫ w, (X - fun _ : Ω ↦ a : Ω → ℝ) w ∂μ) = (∫ w, X w ∂μ) - a := by
    simp only [Pi.sub_apply, integral_sub (hx.integrable one_le_two) (integrable_const _)]
    simp
  have hv := variance_le_expectation_sq (hx.sub (memLp_const a)).aestronglyMeasurable
  rw [variance_eq_integral (hx.sub (memLp_const a)).aemeasurable, he] at hv
  rw [variance_eq_integral hx.aemeasurable]
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at hv
  exact hv

/-- The second term is a variance, so constant projections incur no cost. -/
theorem variance_by_omission (h : Sample μ W) {F : ι → Ω → ℝ}
    (hf : ∀ i, LocalSum μ W 4 (F i)) :
    Var[∑ i, F i; μ] ≤ 8 * energy μ F + 2 * Var[∑ i, omitted μ W F i; μ] := by
  obtain ⟨A, ha, he, eq⟩ := leave_one_out h hf
  let U := ∑ i, total A i
  let V := ∑ i, omitted μ W F i
  let c := ∫ w, V w ∂μ
  have hu : MemLp U 2 μ := memLp_finsetSum' _ fun i _ ↦ ha.total_lp i
  have hv : MemLp V 2 μ := memLp_finsetSum' _ fun i _ ↦ omitted_lp hf i
  have hx := variance_shift_le (memLp_finsetSum' univ fun i _ ↦ (hf i).lp) c
  have e : (∑ i, F i) - (fun _ ↦ c) =ᵐ[μ] U + (V - fun _ ↦ c) := by
    filter_upwards [ae_all_iff.mpr eq] with w hw
    simp only [U, V, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, hw, sum_add_distrib,
      add_sub_assoc]
  have hm := active_sum_mass h ha (fun _ ↦ 1)
  simp only [one_smul, one_pow, one_mul] at hm
  have hU : mass μ U ≤ 4 * energy μ F :=
    hm.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hV : mass μ (V - fun _ ↦ c) = Var[V; μ] :=
    (variance_eq_integral hv.aemeasurable).symm
  refine hx.trans ((le_of_eq (integral_congr_ae (e.fun_comp (fun x ↦ x ^ 2)))).trans
    ((mass_add_bound hu (hv.sub (memLp_const c))).trans ?_))
  rw [hV]
  change _ ≤ 8 * energy μ F + 2 * Var[V; μ]
  linarith only [hU]

end ELU.FiniteOrder
