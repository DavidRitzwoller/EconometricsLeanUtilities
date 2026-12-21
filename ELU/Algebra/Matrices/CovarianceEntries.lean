/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.ResidualCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry bounds and changes of the Gaussian product variance

A lower spectral bound separates every off-diagonal correlation from
both endpoints. Entrywise covariance perturbations control the ratio
of Gaussian product variances, even for repeated coordinates.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I : Type*} {A : Matrix I I ℝ} {c : ℝ}

/-- Apply positive semidefiniteness to the sum and the difference of
two coordinate vectors. No distinctness is required. -/
theorem covariance_abs_le_diagonal_avg [Finite I] (ha : A.PosSemidef) (i j : I) :
    |A i j| ≤ (A i i + A j j) / 2 := by
  classical
  let := Fintype.ofFinite I
  have hs : A j i = A i j := ha.1.apply i j
  have hp := ha.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := ha.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, mulVec_single_one,
    add_dotProduct, sub_dotProduct, single_dotProduct, Pi.add_apply, Pi.sub_apply,
    one_mul, Matrix.col_apply, hs] at hp hm
  rw [abs_le]
  constructor <;> linarith only [hp, hm]

/-- A lower eigenvalue bound strengthens the off-diagonal estimate. -/
theorem covariance_abs_le_of_lower [Fintype I] (ha : A.IsHermitian)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ k, x i * A i k * x k)
    {i j : I} (hij : i ≠ j) :
    |A i j| ≤ (A i i + A j j) / 2 - c := by
  classical
  have hd : (A - diagonal fun _ ↦ c).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (ha.sub (isHermitian_diagonal _)) ?_
    intro x
    rw [sub_mulVec, dotProduct_sub, real_quadratic_apply, sub_nonneg]
    refine le_trans (le_of_eq ?_) (hl x)
    simp only [dotProduct, Pi.star_apply, star_trivial, mulVec_diagonal, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have he := covariance_abs_le_diagonal_avg hd i j
  rw [Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero, Matrix.sub_apply, diagonal_apply_eq,
    Matrix.sub_apply, diagonal_apply_eq] at he
  exact he.trans_eq (by ring)

/-- Entry perturbation around a pair with unit marginal variances. -/
theorem product_variance_factor_error {a b r x e : ℝ} (hx : |x| ≤ 1)
    (ha : |a - 1| ≤ e) (hb : |b - 1| ≤ e) (hr : |r - x| ≤ e) (he : e ≤ 1) :
    |a * b + r ^ 2 - (1 + x ^ 2)| ≤ 6 * e := by
  have hn := (abs_nonneg _).trans ha
  have hb' : |b| ≤ 2 := by linarith [(abs_sub_abs_le_abs_sub b 1), abs_one (α := ℝ)]
  have hr' : |r + x| ≤ 3 := by
    linarith [abs_add_le r x, abs_sub_abs_le_abs_sub r x]
  rw [show a * b + r ^ 2 - (1 + x ^ 2) =
    (a - 1) * b + (b - 1) + (r - x) * (r + x) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  linarith only [hb, mul_le_mul ha hb' (abs_nonneg _) hn,
    mul_le_mul hr hr' (abs_nonneg _) hn]

/-- The two variance factors are uniformly comparable as soon as the
perturbations are at most one half. -/
theorem product_variance_factor_ratio {a b r x e : ℝ} (hx : |x| ≤ 1)
    (ha : |a - 1| ≤ e) (hb : |b - 1| ≤ e) (hr : |r - x| ≤ e) (he : e ≤ 1 / 2) :
    1 / 8 ≤ (a * b + r ^ 2) / (1 + x ^ 2) ∧
    (a * b + r ^ 2) / (1 + x ^ 2) ≤ 8 ∧
    |(a * b + r ^ 2) / (1 + x ^ 2) - 1| ≤ 6 * e := by
  have hd : 0 < 1 + x ^ 2 := by positivity
  have hl : 1 / 2 ≤ a := by linarith [(abs_le.mp ha).1]
  have hk : 1 / 2 ≤ b := by linarith [(abs_le.mp hb).1]
  have hx' : x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hx
  have hu := product_variance_factor_error hx ha hb hr (by linarith)
  refine ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · linarith only [mul_le_mul hl hk (by norm_num) (by linarith), hx', sq_nonneg r]
  · linarith only [(abs_le.mp hu).2, he, sq_nonneg x]
  · rw [div_sub_one hd.ne', abs_div, abs_of_pos hd]
    exact (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans hu

end ELU
