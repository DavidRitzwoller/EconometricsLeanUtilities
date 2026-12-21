/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.CrossGramTail
public import ELU.Probability.Gaussian.GramMatrices.Tails.GramBand
import ELU.Statistics.Selection.ThresholdCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection disagreements after a row transformation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped symmDiff
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {μ : Measure Ω}
  {d : ℕ} {X : Ω → Fin d → I → ℝ} {A P : Matrix I I ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
  {c C L r w q : ℝ} {i k : I}

/-- Width for a Gram entry on the scale of a sum. -/
noncomputable def gramWidth (d : ℕ) (C r L : ℝ) : ℝ :=
  2 * (d * C * (2 * r) + 32 * C * (2 * √r) * quadraticLevel d L)

/-- Local conditions on one pair. The change matrix is I−P. -/
structure GramChange (A P : Matrix I I ℝ) (i k : I) (r : ℝ) : Prop where
  left : |(((1 : Matrix I I ℝ) - P) * A) i k| ≤ 2 * r
  right : |(P * A * ((1 : Matrix I I ℝ) - P)ᵀ) i k| ≤ 2 * r
  first : (((1 : Matrix I I ℝ) - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ) i i ≤ r
  second : (((1 : Matrix I I ℝ) - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ) k k ≤ r
  transformed : (P * A * Pᵀ) i i ≤ 4

theorem GaussianArray.gram_change_tail (h : GaussianArray μ X A B)
    (ha : A.PosSemidef) (hb : B.PosDef) (hc : 0 < C) (hu : ∀ j, hb.1.eigenvalues j ≤ C)
    (hd : 0 < d) (hl : 0 < L) (hk : A k k = 1)
    (hp : GramChange A P i k r) :
    μ.real {ω | gramWidth d C r L < |rowGram (X ω) i k - rowGram (mixRows P (X ω)) i k|} ≤
      4 * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have hv : (((1 : Matrix I I ℝ) - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ha.mul_mul_conjTranspose_same _
  have h₁ := h.crossGram_tail ha hb hc hu ((1 : Matrix I I ℝ) - P) 1 i k hd hl
    (by simpa using hp.left : |(((1 : Matrix I I ℝ) - P) * A * (1 : Matrix I I ℝ)ᵀ) i k| ≤ 2 * r)
    (q := 2 * √r) (by
      rw [transpose_one, Matrix.one_mul, Matrix.mul_one, hk, mul_one]
      exact (sqrt_le_sqrt hp.first).trans (by linarith [sqrt_nonneg r]))
  have h₂ := h.crossGram_tail ha hb hc hu P ((1 : Matrix I I ℝ) - P) i k hd hl hp.right
    (q := 2 * √r) (by
      have he := mul_le_mul hp.transformed hp.second (hv.diag_nonneg (i := k)) (by norm_num)
      exact (sqrt_le_sqrt he).trans_eq (by
        rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]))
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  intro ω hω
  change gramWidth d C r L < |rowGram (X ω) i k - rowGram (mixRows P (X ω)) i k| at hω
  rw [rowGram_sub_mix, gramWidth, two_mul] at hω
  exact or_iff_not_imp_left.mpr fun h1 ↦ lt_of_not_ge fun h2 ↦
    hω.not_ge ((abs_add_le _ _).trans (add_le_add (le_of_not_gt h1) h2))

/-- Compare at a common threshold. Recover a uniform crossing bound by
taking the first term in the minimum in the Gaussian band estimate. -/
theorem GaussianArray.gram_change_selection (h : GaussianArray μ X A B)
    (ha : A.PosSemidef) (hb : B.PosDef) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ j, hb.1.eigenvalues j ≤ C)
    (hlo : ∀ x : Fin d → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hd : 0 < d) (hl : 0 < L) (hi : A i i = 1) (hk : A k k = 1)
    (hn : c ≤ 1 - A i k ^ 2) (hp : GramChange A P i k r)
    (ht : 0 < ∑ j, B j j) (δ : ℝ) (hw : 0 < w) (hW : gramWidth d C r L ≤ w)
    (hq : 0 ≤ q) (hs : 3 * w ≤ q * √(c ^ 2 * ((∑ j, B j j) / 2))) :
    μ.real ({ω | δ ≤ |rowGram (mixRows P (X ω)) i k|} ∆ {ω | δ ≤ |rowGram (X ω) i k|}) ≤
      2 * q + exp (-((∑ j, B j j) / (16 * C))) + 4 * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have h1 := h.gram_change_tail ha hb hC hu hd hl hk hp
  have h2 := h.gram_band i k hi hk (ha.1.apply i k) hb.1 hc hC hn hlo hu ht δ hw
    zero_lt_one hq hs
  rw [symmDiff_comm]
  refine (threshold_disagreement μ (fun ω ↦ rowGram (X ω) i k)
    (fun ω ↦ rowGram (mixRows P (X ω)) i k) δ δ w).trans (add_le_add
      (h2.trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) le_rfl))
      ((measureReal_mono ?_).trans h1))
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_self, abs_zero, add_zero] at hω ⊢
  rw [abs_sub_comm]
  exact hW.trans_lt hω

end ELU
