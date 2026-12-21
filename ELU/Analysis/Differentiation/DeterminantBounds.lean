/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Differentiation.DeterminantSlope
public import ELU.Analysis.Inequalities.ProductComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for a determinant and its first variation

A common entry bound R at least one allows the same polynomial factor
in each estimate.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] {R p q : ℝ} {A B H : Matrix I I ℂ}

theorem complex_sum_le {f : I → ℂ} (h : ∀ i, ‖f i‖ ≤ p) :
    ‖∑ i, f i‖ ≤ Fintype.card I * p := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ ↦ h i)

theorem complex_prod_le {f : I → ℂ} (hR : 1 ≤ R) (h : ∀ i, ‖f i‖ ≤ R) (s : Finset I) :
    ‖∏ i ∈ s, f i‖ ≤ R ^ Fintype.card I := by
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h i)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ hR (card_le_univ _)

theorem complex_prod_change {f g : I → ℂ} (hR : 1 ≤ R) (hp : 0 ≤ p)
    (hf : ∀ i, ‖f i‖ ≤ R) (hg : ∀ i, ‖g i‖ ≤ R)
    (he : ∀ i, ‖f i - g i‖ ≤ p) (s : Finset I) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ R ^ Fintype.card I * (Fintype.card I * p) := by
  have := zero_le_one.trans hR
  have ht := norm_prod_sub_prod_le f g (fun _ ↦ R) (fun _ ↦ p) hf hg (fun _ ↦ hp)
    (fun i ↦ (he i).trans (le_mul_of_one_le_left hp hR)) s
  rw [prod_const, sum_const, nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul (pow_le_pow_right₀ hR (card_le_univ _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) hp) (by positivity)
    (by positivity))

variable [DecidableEq I]

noncomputable def detFactor (I : Type*) [Fintype I] [DecidableEq I] (R : ℝ) :=
  (Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card I * R ^ Fintype.card I

theorem det_change_le (hR : 1 ≤ R) (hp : 0 ≤ p)
    (ha : ∀ i j, ‖A i j‖ ≤ R) (hb : ∀ i j, ‖B i j‖ ≤ R)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ p) :
    ‖A.det - B.det‖ ≤ detFactor I R * p := by
  rw [det_apply', det_apply', ← sum_sub_distrib]
  refine (complex_sum_le (p := R ^ Fintype.card I * (Fintype.card I * p)) ?_).trans_eq
    (by unfold detFactor; ring)
  intro σ
  rw [← mul_sub, norm_mul, norm_perm_sign, one_mul]
  exact complex_prod_change hR hp (fun _ ↦ ha _ _) (fun _ ↦ hb _ _) (fun _ ↦ he _ _) _

theorem detSlope_le (hR : 1 ≤ R) (ha : ∀ i j, ‖A i j‖ ≤ R)
    (hh : ∀ i j, ‖H i j‖ ≤ q) : ‖detSlope A H‖ ≤ detFactor I R * q := by
  rw [detSlope_apply]
  have := zero_le_one.trans hR
  refine (complex_sum_le (p := Fintype.card I * (R ^ Fintype.card I * q)) ?_).trans_eq
    (by unfold detFactor; ring)
  intro σ
  rw [norm_mul, norm_perm_sign, one_mul]
  refine complex_sum_le fun i ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (complex_prod_le hR (fun _ ↦ ha _ _) _) (hh _ _) (norm_nonneg _)
    (by positivity)

theorem detSlope_change_le (hR : 1 ≤ R) (hp : 0 ≤ p)
    (ha : ∀ i j, ‖A i j‖ ≤ R) (hb : ∀ i j, ‖B i j‖ ≤ R)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ p) (hh : ∀ i j, ‖H i j‖ ≤ q) :
    ‖detSlope A H - detSlope B H‖ ≤ detFactor I R * Fintype.card I * p * q := by
  rw [detSlope_apply, detSlope_apply, ← sum_sub_distrib]
  have := zero_le_one.trans hR
  refine (complex_sum_le (p := Fintype.card I *
    (R ^ Fintype.card I * (Fintype.card I * p) * q)) ?_).trans_eq (by unfold detFactor; ring)
  intro σ
  rw [← mul_sub, norm_mul, norm_perm_sign, one_mul, ← sum_sub_distrib]
  refine complex_sum_le fun i ↦ ?_
  rw [← sub_mul, norm_mul]
  exact mul_le_mul (complex_prod_change hR hp (fun _ ↦ ha _ _) (fun _ ↦ hb _ _)
    (fun _ ↦ he _ _) _) (hh _ _) (norm_nonneg _) (by positivity)

end ELU
