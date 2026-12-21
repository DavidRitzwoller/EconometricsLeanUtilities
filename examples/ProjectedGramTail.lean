import ELU.Probability.Gaussian.GramMatrices.Tails.ProjectedGramTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Real Matrix ELU

-- Bound the transformed average using the original covariance.
-- The row covariance may be singular.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → I → ℝ} {A P : Matrix I I ℝ}
    {B : Matrix (Fin d) (Fin d) ℝ} {C L r : ℝ} {i k : I}
    (h : GaussianArray μ X A B) (ha : A.PosSemidef) (hb : B.PosDef)
    (hc : 0 < C) (hu : ∀ j, hb.1.eigenvalues j ≤ C) (hd : 0 < d) (hl : 0 < L)
    (hk : A k k = 1) (hp : GramChange A P i k r) :
    μ.real {ω | C * |A i k| + 32 * C * √(A i i * A k k) * quadraticLevel d L / d +
      gramWidth d C r L / d < |rowGram (mixRows P (X ω)) i k / d|} ≤ 6 * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have h₁ := h.gram_entry_tail ha hb hc hu i k hd hl
  have h₂ := h.gram_change_tail ha hb hc hu hd hl hk hp
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro h1
  by_contra h2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change ¬ gramWidth d C r L < |rowGram (X ω) i k - rowGram (mixRows P (X ω)) i k| at h2
  have h3 := div_le_div_of_nonneg_right (le_of_not_gt h2) hd'.le
  rw [← abs_of_pos hd', ← abs_div, sub_div, abs_of_pos hd'] at h3
  simp only [Set.mem_ofPred_eq] at hω h1
  apply hω.not_ge
  rw [show rowGram (mixRows P (X ω)) i k / d = rowGram (X ω) i k / d -
    (rowGram (X ω) i k / d - rowGram (mixRows P (X ω)) i k / d) by ring]
  exact (abs_sub _ _).trans (add_le_add (le_of_not_gt h1) h3)
