/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.BilinearBounds
public import ELU.Probability.FiniteOrder.PartitionSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The four products for a fixed partition

The two mixed products use orthogonality in a column. The double
interaction uses disjoint support counts in both directions.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : ι → Finset ι → Ω → ℝ} {K : ι → ι → ℝ} {m : ℝ}

/-- Keep the background and both endpoints of the pair. -/
noncomputable def cut (X : ι → Finset ι → Ω → ℝ) (χ : ι → Fin 3)
    (a b : Fin 3) (i j : ι) := single X χ a i + double X χ a b i j

theorem double_weight (h : Sample μ W) (hx : Active μ W X) (hk : Weights K m)
    (χ : ι → Fin 3) {a b : Fin 3} (hab : a ≠ b) (hb : b ≠ 2) :
    (∑ i, ∑ j, |K i j| * mass μ (double X χ a b i j)) ≤ energy μ (total X) :=
  (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (mass_nn _ _) (hk.entry i j)).trans (hx.double_energy h χ hab hb)

theorem double_single (h : Sample μ W) (hx : Active μ W X) (hy : Active μ W Y)
    (hk : Weights K m) (χ : ι → Fin 3) {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) (hab : a ≠ b) :
    Bound μ (paired K (double X χ a b) (fun j _ ↦ single Y χ b j))
      (√(energy μ (total X)) * √(energy μ (total Y))) := by
  let F := fun j ↦ ∑ i, K i j • double X χ a b i j
  have hf j : MemLp (F j) 2 μ := memLp_finsetSum' _ fun i _ ↦ (hx.lp i _).const_smul _
  have he : energy μ F ≤ energy μ (total X) := by
    refine (sum_le_sum fun j _ ↦
      (hx.double_sep χ ha hab j).mass_le h (fun i ↦ hk.entry i j)).trans ?_
    unfold energy
    rw [sum_comm]
    exact hx.double_energy h χ hab hb
  have hu := (dot_bound hf (hy.single_sep χ hb).lp).mono
    (root_mono he (hy.single_energy h χ b))
  refine hu.congr (Eventually.of_forall fun w ↦ ?_)
  unfold paired
  rw [sum_comm]
  simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]

theorem single_single (h : Sample μ W) (hx : Active μ W X) (hy : Active μ W Y)
    (hk : Weights K m) (χ : ι → Fin 3) :
    Bound μ (form K (single X χ 0) (single Y χ 1))
      (√(energy μ (total X)) * √(energy μ (total Y))) := by
  have hf := hx.single_sep χ (by decide : (0 : Fin 3) ≠ 2)
  have hg := hy.single_sep χ (by decide : (1 : Fin 3) ≠ 2)
  refine ⟨form_int _ hf.lp hg.lp,(separate_bilinear h hk hf hg (hx.single_meas _ _) ?_).trans
    (root_mono (hx.single_energy h χ 0) (hy.single_energy h χ 1))⟩
  intro i hi j
  have he := single_color hi
  by_cases e : i = j
  · subst j
    have hz : single Y χ 1 i = 0 := by
      by_contra hn
      exact (by decide : (0 : Fin 3) ≠ 1) (he.symm.trans (single_color hn))
    rw [hz]
    exact measurable_const
  exact (hy.single_meas χ 1 j).mono (info_others (by simp [background,e,he])) le_rfl

/-- A common partition works for all four terms of the centered expansion. -/
theorem fixed_partition (h : Sample μ W) (hx : Active μ W X) (hy : Active μ W Y)
    (hk : Weights K m) (χ : ι → Fin 3) :
    Bound μ (paired K (cut X χ 0 1) (cut Y χ 1 0))
      (4 * (√(energy μ (total X)) * √(energy μ (total Y)))) := by
  have h₁ := single_single h hx hy hk χ
  have h₂ := double_single h hx hy hk χ (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2) (by decide)
  have h₃ := double_single h hy hx hk χ (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2) (by decide)
  rw [paired_symm hk,mul_comm] at h₃
  have h₄ := (paired_bound hk (A := double X χ 0 1) (B := double Y χ 1 0)
    (fun i _ ↦ hx.lp i _) (fun i _ ↦ hy.lp i _)).mono (root_mono
      (double_weight h hx hk χ (by decide) (by decide))
      (double_weight h hy hk χ (by decide) (by decide)))
  refine (((h₁.add h₂).add (h₃.add h₄)).mono (by linarith)).congr (Eventually.of_forall fun w ↦ ?_)
  simp only [form,paired,cut,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

end ELU.FiniteOrder
