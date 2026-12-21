/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.GramEntryTail
public import ELU.Algebra.Matrices.RowGram
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large changes of row inner products under a linear transformation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} {d : ℕ}
  {X : Ω → Fin d → I → ℝ} {A : Matrix I I ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
  {C L r q : ℝ}

/-- Multiply two rows of different linear images of the same array. -/
noncomputable def crossGram (P Q : Matrix I I ℝ) (z : Fin d → I → ℝ) (i k : I) : ℝ :=
  ∑ j, mixRows P z j i * mixRows Q z j k

theorem GaussianArray.crossGram_tail (h : GaussianArray μ X A B)
    (ha : A.PosSemidef) (hb : B.PosDef) (hc : 0 < C) (hu : ∀ j, hb.1.eigenvalues j ≤ C)
    (P Q : Matrix I I ℝ) (i k : I) (hd : 0 < d) (hl : 0 < L)
    (hr : |(P * A * Qᵀ) i k| ≤ r)
    (hq : √((P * A * Pᵀ) i i * (Q * A * Qᵀ) k k) ≤ q) :
    μ.real {ω | d * C * r + 32 * C * q * quadraticLevel d L <
      |crossGram P Q (X ω) i k|} ≤ 2 * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have hm : (fromRows P Q * A * (fromRows P Q)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ha.mul_mul_conjTranspose_same _
  have ht := (h.rows (fromRows P Q)).gram_entry_tail hm hb hc hu (.inl i) (.inr k) hd hl
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols] at ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := quadraticLevel_pos d hl
  refine le_trans (measureReal_mono ?_) ht
  intro ω hω
  change _ < |crossGram P Q (X ω) i k| at hω
  change C * |(P * A * Qᵀ) i k| + 32 * C * √((P * A * Pᵀ) i i * (Q * A * Qᵀ) k k) *
    quadraticLevel d L / d < |crossGram P Q (X ω) i k / d|
  rw [abs_div, abs_of_pos hd', lt_div_iff₀ hd', add_mul, div_mul_cancel₀ _ hd'.ne']
  linarith only [hω, mul_le_mul_of_nonneg_left hr (mul_pos hd' hc).le,
    mul_le_mul_of_nonneg_left hq (mul_pos hc hp).le]

variable [DecidableEq I]

theorem mixRows_one (z : Fin d → I → ℝ) : mixRows (1 : Matrix I I ℝ) z = z := by
  funext j i
  simp [mixRows, Matrix.one_apply, ite_mul]

/-- Telescope the two factors of a changed Gram entry. -/
theorem rowGram_sub_mix (P : Matrix I I ℝ) (z : Fin d → I → ℝ) (i k : I) :
    rowGram z i k - rowGram (mixRows P z) i k =
      crossGram (1 - P) 1 z i k + crossGram P (1 - P) z i k := by
  have he (j a) : mixRows (1 - P) z j a = z j a - mixRows P z j a := by
    simp [mixRows, Matrix.sub_apply, sub_mul, sum_sub_distrib, Matrix.one_apply, ite_mul]
  simp only [rowGram, crossGram, he, mixRows_one, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

end ELU
