/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianPairRotation
public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail
public import ELU.Probability.Gaussian.Likelihood.VarianceEvent
import Mathlib.Tactic.Ring

/-!
# A fixed event for tails of weighted Gaussian products

The sum and difference coordinates diagonalize every covariance
matrix in this family. The event itself has no covariance parameters.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

variable {d : ℕ} {a r : ℝ}

/-- Weighted difference of sums of squares in the diagonal basis. -/
noncomputable def diagonalGram (w : Fin d → ℝ) (z : PairSample d) : ℝ :=
  (∑ j, w j * (((z j).1 ^ 2 - (z j).2 ^ 2) / 2)) / d

/-- Include the boundary in both tails. -/
def gramEvent (w : Fin d → ℝ) (δ : ℝ) : Set (PairSample d) :=
  {z | δ ≤ |diagonalGram w z|}

theorem measurableSet_gramEvent (w : Fin d → ℝ) (δ : ℝ) :
    MeasurableSet (gramEvent w δ) := by
  have h : Measurable (diagonalGram w) := by unfold diagonalGram; fun_prop
  exact measurableSet_le measurable_const h.norm

theorem diagonalGram_identDistrib (w : Fin d → ℝ) (ha : 0 < a) (hr : |r| ≤ 1) :
    IdentDistrib (diagonalGram w) (gaussianGram w a r)
      (varianceSample d (a * (1+r)) (a * (1-r))) (Measure.pi fun _ : Fin d ↦ standardPair) := by
  let μ := normalPair (a * (1+r)) (a * (1-r))
  let f (z : ℝ × ℝ) := (z.1 ^ 2 - z.2 ^ 2) / 2
  let g (z : ℝ × ℝ) := a * gaussianProduct r z
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g gaussianProduct; fun_prop
  have hu := iIndepFun_pi (μ := fun _ : Fin d ↦ μ) (X := fun _ ↦ f) (fun _ ↦ hf.aemeasurable)
  have hv := iIndepFun_pi (μ := fun _ : Fin d ↦ standardPair)
    (X := fun _ ↦ g) (fun _ ↦ hg.aemeasurable)
  have hd := independent_vector_identDistrib hu hv fun j ↦
    (((measurePreserving_eval (fun _ : Fin d ↦ μ) j).hasLaw.identDistrib HasLaw.id).comp hf).trans
      ((normalPair_difference_law ha hr).trans ((HasLaw.id.identDistrib
        (measurePreserving_eval (fun _ : Fin d ↦ standardPair) j).hasLaw).comp hg))
  have he := hd.comp (show Measurable (fun y : Fin d → ℝ ↦ (∑ j, w j * y j) / d) by fun_prop)
  have hh : (fun z : PairSample d ↦ (∑ j, w j * g (z j)) / d) = gaussianGram w a r := by
    funext z
    unfold gaussianGram g
    simp only [mul_sum, Finset.sum_div]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [Function.comp_def, hh] at he
  exact he

theorem gaussianGramTail_eq_varianceProb (w : Fin d → ℝ) (δ : ℝ) (ha : 0 < a) (hr : |r| ≤ 1) :
    gaussianGramTail w δ a r = varianceProb (gramEvent w δ) (a * (1+r)) (a * (1-r)) := by
  have hs : MeasurableSet {x : ℝ | δ ≤ |x|} :=
    measurableSet_le measurable_const measurable_id.norm
  exact congrArg ENNReal.toReal ((diagonalGram_identDistrib w ha hr).symm.measure_mem_eq hs)

theorem gramEvent_symm (w : Fin d → ℝ) (δ u v : ℝ) :
    varianceProb (gramEvent w δ) u v = varianceProb (gramEvent w δ) v u := by
  have hh := measurePreserving_pi (fun _ : Fin d ↦ normalPair u v)
    (fun _ ↦ normalPair v u) (f := fun _ ↦ Prod.swap) (fun _ ↦ Measure.measurePreserving_swap)
  have he : (fun z : PairSample d ↦ fun j ↦ (z j).swap) ⁻¹' (gramEvent w δ) = gramEvent w δ := by
    ext z
    have heq : diagonalGram w (fun j ↦ (z j).swap) = -diagonalGram w z := by
      unfold diagonalGram
      rw [← neg_div, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun j _ ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; ring
    simp only [gramEvent, Set.mem_preimage, Set.mem_ofPred_eq, heq, abs_neg]
  have hm := (hh.hasLaw.identDistrib HasLaw.id).measure_mem_eq (measurableSet_gramEvent w δ)
  rw [he] at hm
  exact congrArg ENNReal.toReal hm

end ELU
