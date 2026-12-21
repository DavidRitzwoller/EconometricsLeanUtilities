/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.CoordinateExpansion
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Second moments on distinct sets of coordinates

Orthogonality applies even when the coordinate sets overlap.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal RealInnerProductSpace
namespace ELU.FiniteOrder

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uncentered second moment. -/
noncomputable def mass (μ : Measure Ω) (X : Ω → ℝ) := ∫ w, X w ^ 2 ∂μ

/-- Sum of the second moments. -/
noncomputable def energy [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ) := ∑ i, mass μ (X i)

section Basic

variable {X Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem mass_nn (μ : Measure Ω) (X : Ω → ℝ) : 0 ≤ mass μ X :=
  integral_nonneg fun _ ↦ sq_nonneg _

omit [IsProbabilityMeasure μ] in
theorem mass_zero (μ : Measure Ω) : mass μ 0 = 0 := by simp [mass]

omit [IsProbabilityMeasure μ] in
theorem mass_smul (c : ℝ) (X : Ω → ℝ) : mass μ (c • X) = c ^ 2 * mass μ X := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

omit [IsProbabilityMeasure μ] in
theorem energy_nn [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ) : 0 ≤ energy μ X :=
  sum_nonneg fun _ _ ↦ mass_nn _ _

omit [IsProbabilityMeasure μ] in
theorem integral_abs_mul (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    (∫ w, |X w * Y w| ∂μ) ≤ √(mass μ X) * √(mass μ Y) := by
  have h {F : Ω → ℝ} (hf : MemLp F 2 μ) : ‖hf.abs.toLp |F|‖ = √(mass μ F) := by
    rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf.abs.coeFn_toLp] with w hw
    simp [hw,sq_abs]
  rw [← h hx,← h hy]
  refine le_trans (le_of_eq ?_) (real_inner_le_norm _ _)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.abs.coeFn_toLp,hy.abs.coeFn_toLp] with w hw hv
  simp [hw,hv,abs_mul,mul_comm]

omit [IsProbabilityMeasure μ] in
theorem integral_abs_dot [Fintype ι] {F G : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (F i) 2 μ) (hg : ∀ i, MemLp (G i) 2 μ) :
    (∫ w, |∑ i, F i w * G i w| ∂μ) ≤ √(energy μ F) * √(energy μ G) := by
  have hi (i) : Integrable (fun w ↦ F i w * G i w) μ := (hf i).integrable_mul (hg i)
  refine (integral_mono (integrable_finsetSum _ fun i _ ↦ hi i).abs
    (integrable_finsetSum _ fun i _ ↦ (hi i).abs) (fun w ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [integral_finsetSum _ fun i _ ↦ (hi i).abs]
  exact (sum_le_sum fun i _ ↦ integral_abs_mul (hf i) (hg i)).trans
    (Real.sum_sqrt_mul_sqrt_le _ (fun i ↦ mass_nn μ (F i)) (fun i ↦ mass_nn μ (G i)))

omit [IsProbabilityMeasure μ] in
theorem mass_sum {F : ι → Ω → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, MemLp (F i) 2 μ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ w, F i w * F j w ∂μ) = 0) :
    mass μ (∑ i ∈ s, F i) = ∑ i ∈ s, mass μ (F i) := by
  classical
  have hi (i) (hi : i ∈ s) (j) (hj : j ∈ s) : Integrable (fun w ↦ F i w * F j w) μ :=
    (hf i hi).integrable_mul (hf j hj)
  simp only [mass,Finset.sum_apply,sq,sum_mul,mul_sum]
  simp_rw [show ∀ w, (∑ x ∈ s, ∑ i ∈ s, F i w * F x w) = ∑ i ∈ s, ∑ x ∈ s, F i w * F x w
    from fun _ ↦ sum_comm]
  rw [integral_finsetSum _ fun i hi' ↦ integrable_finsetSum _ (hi i hi')]
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [integral_finsetSum _ (hi i hi'),sum_eq_single_of_mem i hi'
    (fun j hj h ↦ ho i hi' j hj h.symm)]

end Basic

variable {E : Type*} [MeasurableSpace E] [Fintype ι] [DecidableEq ι] {W : ι → Ω → E}
    {s t : Finset ι} {X Y : Ω → ℝ}

theorem Atom.orthogonal (h : Sample μ W) (hx : Atom μ W s X) (hy : Atom μ W t Y)
    (hne : s ≠ t) : (∫ w, X w * Y w ∂μ) = 0 := by
  by_cases he : s ⊆ t
  · obtain ⟨i,hi,hj⟩ := not_subset.mp (show ¬ t ⊆ s from fun ha ↦ hne (Subset.antisymm he ha))
    simp_rw [mul_comm (X _)]
    exact triple_orthogonal (h.le _) hy.lp hx.lp (hx.meas.mono (info_others hj) le_rfl)
      (hy.zero i hi)
  obtain ⟨i,hi,hj⟩ := not_subset.mp he
  exact triple_orthogonal (h.le _) hx.lp hy.lp (hy.meas.mono (info_others hj) le_rfl)
    (hx.zero i hi)

/-- Parseval identity for any subcollection of the expansion. -/
theorem atom_mass (h : Sample μ W) {F : Finset ι → Ω → ℝ}
    (hf : ∀ t, Atom μ W t (F t)) (S : Finset (Finset ι)) :
    mass μ (∑ t ∈ S, F t) = ∑ t ∈ S, mass μ (F t) :=
  mass_sum S (fun i _ ↦ (hf i).lp) fun i _ j _ hn ↦ (hf i).orthogonal h (hf j) hn

end ELU.FiniteOrder
