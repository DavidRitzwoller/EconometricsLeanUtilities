/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.WeightedProductTail
public import ELU.Probability.Gaussian.Arrays.GaussianRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Concentration of a Gram entry about its covariance scale
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω} {d : ℕ}
  {G : Ω → Fin d → I → ℝ} {A : Matrix I I ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
  {w : Fin d → ℝ} {C L : ℝ}

theorem GaussianArray.weighted_product_tail (h : GaussianArray μ G A 1)
    (ha : A.PosSemidef) (hc : 0 < C) (hw : ∀ j, |w j| ≤ C) (i k : I)
    (hd : 0 < d) (hl : 0 < L) :
    μ.real {ω | C * |A i k| + 32 * C * √(A i i * A k k) * quadraticLevel d L / d <
      |(∑ j, w j * (G ω j i * G ω j k)) / d|} ≤ 2 * exp (-L) := by
  let a := √(A i i * A k k)
  let r := A i k / a
  have hr : |r| ≤ 1 := by
    rcases (ha.diag_nonneg (i := i)).eq_or_lt with hi | hi
    · simp [r, a, ← hi]
    rcases (ha.diag_nonneg (i := k)).eq_or_lt with hk | hk
    · simp [r, a, ← hk]
    rw [show r = A i k / (√(A i i) * √(A k k)) by simp [r, a, sqrt_mul hi.le]]
    exact (h.pair ⟨0,hd⟩ i k).abs_corr_le hi hk
  have hv : |a * r| ≤ |A i k| := by
    by_cases h0 : a = 0
    · simp [h0]
    · exact le_of_eq (by rw [show a * r = A i k from mul_div_cancel₀ _ h0])
  let D := C * |A i k| + 32 * C * a * quadraticLevel d L / d
  have hs : MeasurableSet {x : ℝ | D < |x|} :=
    measurableSet_lt measurable_const measurable_id.norm
  have he := congrArg ENNReal.toReal ((h.gram_identDistrib w i k).measure_mem_eq hs)
  refine le_trans he.le (le_trans (measureReal_mono ?_) (gaussianProduct_weighted_tail hc hw hr hl))
  intro z hz
  change D < |gaussianGram w a r z| at hz
  exact lt_of_not_ge fun hz' ↦ hz.not_ge ((gaussianGram_bound hc hw hr hl (sqrt_nonneg _)
    z hz').trans (add_le_add (mul_le_mul_of_nonneg_left hv hc.le) le_rfl))

/-- No lower variance or nonsingularity assumption on the rows is needed. -/
theorem GaussianArray.gram_entry_tail (h : GaussianArray μ G A B)
    (ha : A.PosSemidef) (hb : B.PosDef) (hc : 0 < C)
    (hu : ∀ j, hb.1.eigenvalues j ≤ C) (i k : I) (hd : 0 < d) (hl : 0 < L) :
    μ.real {ω | C * |A i k| + 32 * C * √(A i i * A k k) * quadraticLevel d L / d <
      |(∑ j, G ω j i * G ω j k) / d|} ≤ 2 * exp (-L) := by
  obtain ⟨Z,hz,-,he⟩ := h.weighted_gram hb
  simp_rw [he]
  exact hz.weighted_product_tail ha hc (fun j ↦
    (abs_of_pos (hb.eigenvalues_pos j)).le.trans (hu j)) i k hd hl

end ELU
