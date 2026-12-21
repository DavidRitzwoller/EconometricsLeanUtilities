/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayTaylor
public import ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common linear approximation for two Gaussian Gram covariances

A bound on one marginal tail on an entrywise neighborhood is enough.
The coefficients are the same at both endpoints.
-/

@[expose] public section
open MeasureTheory Real Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
  {A B : Matrix I I ℝ} {i j : I} {r q R δ : ℝ} {w : Fin d → ℝ}

/-- Relabel or duplicate the rows of a positive semidefinite covariance
without changing the corresponding Gram events. -/
theorem weightedGramCov_submatrix {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J]
    (ha : A.PosSemidef) (f : K → I) (w : J → ℝ) (δ : ℝ) (i j k l : K) :
    weightedGramCov w δ (A.submatrix f f) i j k l =
      weightedGramCov w δ A (f i) (f j) (f k) (f l) := by
  classical
  have h := gaussianArray_sample J ha
  rw [(h.restrictRows f).weightedGramCov_eq (ha.submatrix f), h.weightedGramCov_eq ha]
  rfl

/-- Coefficients of the diagonal perturbation at the identity. -/
noncomputable def gramCovWeight (w : Fin d → ℝ) (δ : ℝ) (i j k l : I) : I → ℝ :=
  arrayCovWeight (weightedGramEvent w δ i j) (weightedGramEvent w δ k l)

theorem gramCovWeight_bound (w : Fin d → ℝ) (δ : ℝ) (i j k l a : I) :
    |gramCovWeight w δ i j k l a| ≤ 24 * quadraticLevel (d * Fintype.card I) 1 := by
  simpa only [gramCovWeight, Fintype.card_prod, Fintype.card_fin] using
    arrayCovWeight_bound (rowSignInvariant_weightedGramEvent w δ i j)
      (rowSignInvariant_weightedGramEvent w δ k l) (measurableSet_weightedGramEvent _ _ _ _)
      (measurableSet_weightedGramEvent _ _ _ _) a

omit [Fintype I] in
theorem identity_segment_entry (hp : ∀ a b, |A a b - (1 : Matrix I I ℝ) a b| ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a b : I) :
    |(1 + t • (A - 1)) a b - (1 : Matrix I I ℝ) a b| ≤ r := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, add_sub_cancel_left,
    abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hp a b)

theorem weightedGramCov_remainder (k l : I) (hij : i ≠ j) (ha : A.IsHermitian)
    (hr : 0 ≤ r) (hr' : Fintype.card I * r ≤ 3 / 4)
    (hp : ∀ a b, |A a b - (1 : Matrix I I ℝ) a b| ≤ r)
    (hR : 1 ≤ R) (hq : exp (-R) ≤ q)
    (hs : ∀ u v c : ℝ, |u - 1| ≤ r → |v - 1| ≤ r → |c| ≤ r →
      gaussianGramTail w δ √(u * v) (c / √(u * v)) ≤ q) :
    |weightedGramCov w δ A i j k l - weightedGramCov w δ 1 i j k l -
      ∑ a, (A a a - 1) * gramCovWeight w δ i j k l a| ≤
        374 * (4 * (Fintype.card I * r)) ^ 2 * quadraticLevel (d * Fintype.card I) R ^ 2 * q := by
  have h := arrayCov_entry_remainder (rowSignInvariant_weightedGramEvent w δ i j)
    (rowSignInvariant_weightedGramEvent w δ k l) (measurableSet_weightedGramEvent _ _ _ _)
    (measurableSet_weightedGramEvent _ _ _ _) ha hr hr' hp hR hq
  rw [Fintype.card_prod, Fintype.card_fin] at h
  refine h (fun t ht hps ↦ ?_)
  rw [weightedGramEvent_probability hps]
  apply hs
  · simpa only [Matrix.one_apply_eq] using identity_segment_entry hp ht i i
  · simpa only [Matrix.one_apply_eq] using identity_segment_entry hp ht j j
  · simpa only [Matrix.one_apply_ne hij, sub_zero] using identity_segment_entry hp ht i j

theorem weightedGramCov_linear_change (k l : I) (hij : i ≠ j)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hr : 0 ≤ r) (hr' : Fintype.card I * r ≤ 3 / 4)
    (hp : ∀ a b, |A a b - (1 : Matrix I I ℝ) a b| ≤ r)
    (hp' : ∀ a b, |B a b - (1 : Matrix I I ℝ) a b| ≤ r)
    (hR : 1 ≤ R) (hq : exp (-R) ≤ q)
    (hs : ∀ u v c : ℝ, |u - 1| ≤ r → |v - 1| ≤ r → |c| ≤ r →
      gaussianGramTail w δ √(u * v) (c / √(u * v)) ≤ q) :
    |weightedGramCov w δ A i j k l - weightedGramCov w δ B i j k l -
      ∑ a, (A a a - B a a) * gramCovWeight w δ i j k l a| ≤
        748 * (4 * (Fintype.card I * r)) ^ 2 * quadraticLevel (d * Fintype.card I) R ^ 2 * q := by
  have h1 := weightedGramCov_remainder k l hij ha hr hr' hp hR hq hs
  have h2 := weightedGramCov_remainder k l hij hb hr hr' hp' hR hq hs
  have he (a : I) : (A a a - B a a) * gramCovWeight w δ i j k l a =
      (A a a - 1) * gramCovWeight w δ i j k l a -
        (B a a - 1) * gramCovWeight w δ i j k l a := by ring
  simp_rw [he, sum_sub_distrib]
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  refine le_trans ?_ (abs_sub _ _)
  exact le_of_eq (congrArg abs (by ring))

end ELU
