/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GramVarianceChange
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramApproximation
public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail
public import ELU.Algebra.Matrices.CovarianceEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changes in Gaussian product tails by normal approximation

The argument requires no lower bound for the smaller eigenvalue of
the pair covariance matrix. In particular, it includes squares.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Real
namespace ELU

universe u

variable {d : ℕ} {w : Fin d → ℝ} {a b c x y z R : ℝ}

/-- Normal approximation using the exact mean and variance. -/
noncomputable def gramNormalTail (w : Fin d → ℝ) (δ a b c : ℝ) : ℝ :=
  (gaussianReal ((∑ j, w j) / d * c)
    ((∑ j, w j ^ 2) / (d : ℝ) ^ 2 * (a * b + c ^ 2)).toNNReal).real {z | δ ≤ |z|}

theorem gramNormalTail_change (hw : 0 < ∑ j, w j ^ 2)
    (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    (hb' : b ≤ 2) (hx' : x ≤ 2) (hc : |c| ≤ 2) (hz : |z| ≤ 2)
    (hu : |a - x| ≤ R) (hv : |b - y| ≤ R) (hr : |c - z| ≤ R) (δ : ℝ) :
    |gramNormalTail w δ a b c - gramNormalTail w δ x y z| ≤ 36 * √d * R := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast weight_dim_pos hw
  have hh := gram_factor_change (by rwa [abs_of_pos (by linarith : 0 < b)])
    (by rwa [abs_of_pos (by linarith : 0 < x)]) hc hz hu hv hr
  have h1 := gram_factor_lower ha hb c
  have h2 := gram_factor_lower hx hy z
  have hq : 0 < (∑ j, w j ^ 2) / (d : ℝ) ^ 2 := by positivity
  have hl := gram_location_change hw h1 hr
  have hs := log_sqrt_scale_change hq h1 h2
  refine (gaussian_tail_location_scale δ _ _ (mul_pos hq (by linarith : 0 < a * b + c ^ 2))
    (mul_pos hq (by linarith : 0 < x * y + z ^ 2))).trans ?_
  have he := le_mul_of_one_le_left ((abs_nonneg _).trans hr) (one_le_sqrt.mpr hd)
  linarith only [hl, hs, hh, he]

variable {Ω Ω' : Type u} {I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite I]
  {μ : Measure Ω} {ν : Measure Ω'} {G : Ω → Fin d → I → ℝ} {H : Ω' → Fin d → I → ℝ}
  {A B : Matrix I I ℝ} {C K : ℝ}

/-- The normal approximation directly in the scale and correlation parameters. -/
theorem GaussianArray.gramTail_normal (h : GaussianArray μ G A 1)
    (hB : BerryEsseen.{u} C) (hc : 0 ≤ C) (i k : I) (ha : 0 < A i i) (hb : 0 < A k k)
    (hw : 0 < ∑ j, w j ^ 2) (hk : ∀ j, |w j / √(∑ l, w l ^ 2)| ≤ K) (δ : ℝ) :
    let a := √(A i i * A k k)
    |gaussianGramTail w δ a (A i k / a) - gramNormalTail w δ (A i i) (A k k) (A i k)| ≤
      2 * (C * (64 * K)) := by
  dsimp only
  rw [← h.gram_tail w i k δ]
  exact h.gram_tail_error hB hc i k ha hb hw hk δ

theorem GaussianArray.gramTail_change (h : GaussianArray μ G A 1)
    (g : GaussianArray ν H B 1) (hB : BerryEsseen.{u} C) (hc : 0 ≤ C)
    (hw : 0 < ∑ j, w j ^ 2) (hk : ∀ j, |w j / √(∑ l, w l ^ 2)| ≤ K)
    (i k : I) (hA : A.PosSemidef) (hP : B.PosSemidef)
    (ha : A i i ∈ Set.Icc (1 / 2 : ℝ) 2) (hb : A k k ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hx : B i i ∈ Set.Icc (1 / 2 : ℝ) 2) (hy : B k k ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hu : |A i i - B i i| ≤ R) (hv : |A k k - B k k| ≤ R) (hr : |A i k - B i k| ≤ R)
    (δ : ℝ) :
    let a := √(A i i * A k k)
    let b := √(B i i * B k k)
    |gaussianGramTail w δ a (A i k / a) - gaussianGramTail w δ b (B i k / b)| ≤
      256 * C * K + 36 * √d * R := by
  dsimp only
  have hi := h.gramTail_normal hB hc i k (by linarith [ha.1]) (by linarith [hb.1]) hw hk δ
  have hj := g.gramTail_normal hB hc i k (by linarith [hx.1]) (by linarith [hy.1]) hw hk δ
  have he := gramNormalTail_change hw ha.1 hb.1 hx.1 hy.1 hb.2 hx.2
    ((covariance_abs_le_diagonal_avg hA i k).trans (by linarith [ha.2,hb.2]))
    ((covariance_abs_le_diagonal_avg hP i k).trans (by linarith [hx.2,hy.2]))
    hu hv hr δ
  dsimp only at hi hj
  rw [abs_sub_comm] at hj
  refine (abs_sub_le _ _ _).trans ((add_le_add hi
    ((abs_sub_le _ _ _).trans (add_le_add he hj))).trans ?_)
  exact le_of_eq (by ring)

end ELU
