/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Positivity

/-!
# Uniformly bounded operators on Hilbert direct sums
-/

@[expose] public section
open scoped RealInnerProductSpace
namespace ELU

variable {I : Type*} {E F : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)] {r : ℝ}

theorem hilbert_energy (x : lp E 2) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using lp.hasSum_inner (𝕜 := ℝ) x x

theorem hilbert_norm_le {x : lp E 2} {y : lp F 2} (hr : 0 ≤ r)
    (h : ∀ i, ‖y i‖ ≤ r * ‖x i‖) : ‖y‖ ≤ r * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun i ↦ ?_) (hilbert_energy y) ((hilbert_energy x).mul_left (r ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

omit [∀ i, InnerProductSpace ℝ (F i)] in
theorem hilbert_mem {x : lp E 2} {y : ∀ i, F i}
    (h : ∀ i, ‖y i‖ ≤ r * ‖x i‖) : Memℓp y 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) (fun i ↦ ?_)
    ((hilbert_energy x).summable.mul_left (r ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- The operator with the given diagonal blocks, including infinite sums. -/
noncomputable def hilbertBlocks (A : ∀ i, E i →L[ℝ] F i) (hr : 0 ≤ r)
    (h : ∀ i x, ‖A i x‖ ≤ r * ‖x‖) : lp E 2 →L[ℝ] lp F 2 := by
  let T : lp E 2 →ₗ[ℝ] lp F 2 :=
    { toFun := fun x ↦ ⟨fun i ↦ A i (x i), hilbert_mem (x := x) (fun i ↦ h _ _)⟩
      map_add' := fun x y ↦ by
        apply lp.ext
        funext i
        exact map_add (A i) (x i) (y i)
      map_smul' := fun a x ↦ by
        apply lp.ext
        funext i
        exact map_smul (A i) a (x i) }
  exact T.mkContinuous r fun x ↦ hilbert_norm_le hr fun i ↦ h _ _

theorem hilbertBlocks_apply (A : ∀ i, E i →L[ℝ] F i) (hr : 0 ≤ r)
    (h : ∀ i x, ‖A i x‖ ≤ r * ‖x‖) (x : lp E 2) (i : I) :
    hilbertBlocks A hr h x i = A i (x i) := rfl

end ELU
