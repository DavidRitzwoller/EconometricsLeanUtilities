/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.FixedPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Counting active coefficients in a column

Grouping by the active set leaves at most four nonzero coefficients
per group. The row bound then controls the sum over columns.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : ι → Finset ι → Ω → ℝ} {K : ι → ι → ℝ} {m : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Atom.smul {s : Finset ι} {F : Ω → ℝ} (hf : Atom μ W s F) (a : ℝ) :
    Atom μ W s (a • F) := by
  refine ⟨hf.lp.const_smul _,measurable_const.mul hf.meas,fun i hi ↦ ?_⟩
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [hf.zero i hi] with w hw
  rw [Pi.smul_apply,hw,Pi.zero_apply,smul_zero]

omit [IsProbabilityMeasure μ] in
theorem active_site_mass (hx : Active μ W X) (s : Finset ι) (a : ι → ℝ) :
    mass μ (∑ i, a i • X i s) ≤ 4 * ∑ i, a i ^ 2 * mass μ (X i s) := by
  let F := fun i ↦ a i • X i s
  have hf i : MemLp (F i) 2 μ := (hx.atom i s).lp.const_smul _
  have he : (∑ i, a i • X i s) = ∑ i ∈ s, F i := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
    have e : X i s = 0 := by by_contra hn; exact hi (hx.site i s hn)
    simp [F,e]
  by_cases hs : s.card ≤ 4
  · rw [he]
    have hi := (memLp_finsetSum' s fun i _ ↦ hf i).integrable_sq
    have ht := (integrable_finsetSum s fun i _ ↦ (hf i).integrable_sq).const_mul (4 : ℝ)
    refine (integral_mono hi ht fun w ↦ ?_).trans ?_
    · rw [Finset.sum_apply]
      exact (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ F i w)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [integral_const_mul,integral_finsetSum _ fun i _ ↦ (hf i).integrable_sq]
    change 4 * (∑ i ∈ s, mass μ (F i)) ≤ _
    simp only [F,mass_smul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (mass_nn _ _)) (by norm_num)
  have hz i : X i s = 0 := by by_contra hn; exact hs (hx.order i s hn)
  simp [hz,mass_zero]

/-- Weighted centered sum estimate with the order as a multiplicity bound. -/
theorem active_sum_mass (h : Sample μ W) (hx : Active μ W X) (a : ι → ℝ) :
    mass μ (∑ i, a i • total X i) ≤ 4 * ∑ i, a i ^ 2 * mass μ (total X i) := by
  have ha s : Atom μ W s (∑ i, a i • X i s) :=
    sum_induction _ _ (fun _ _ ↦ Atom.add) atom_zero (fun i _ ↦ (hx.atom i s).smul _)
  simp only [total,Finset.smul_sum]
  rw [sum_comm,atom_mass h ha]
  refine (sum_le_sum fun s _ ↦ active_site_mass hx s a).trans_eq ?_
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum,atom_mass h (hx.atom _)]

theorem active_columns (h : Sample μ W) (hx : Active μ W X) (hk : Weights K m) :
    energy μ (fun j ↦ ∑ i, K i j • total X i) ≤ 4 * m * energy μ (total X) := by
  refine (sum_le_sum fun j _ ↦ active_sum_mass h hx (fun i ↦ K i j)).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc,energy,mul_sum (a := m)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by norm_num)
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ((sum_le_sum fun j _ ↦ ?_).trans (hk.row i)) (mass_nn _ _)
  rw [← sq_abs,sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (hk.entry i j)

/-- The mixed product with only the first vector centered. -/
theorem active_mixed (h : Sample μ W) (hx : Active μ W X) (hk : Weights K m)
    {G : ι → Ω → ℝ} (hg : ∀ j, MemLp (G j) 2 μ) :
    Bound μ (form K (total X) G) (2 * (√(energy μ (total X)) * √(m * energy μ G))) := by
  have hf j : MemLp (∑ i, K i j • total X i) 2 μ :=
    memLp_finsetSum' _ fun i _ ↦ (hx.total_lp i).const_smul _
  refine ((dot_bound hf hg).mono ((root_mono (active_columns h hx hk) le_rfl).trans_eq
    ?_)).congr (Eventually.of_forall fun w ↦ ?_)
  · rw [Real.sqrt_mul (by have := hk.nonneg; positivity),Real.sqrt_mul (by norm_num),
      Real.sqrt_mul hk.nonneg,show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    ring
  unfold form
  rw [sum_comm]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]

end ELU.FiniteOrder
