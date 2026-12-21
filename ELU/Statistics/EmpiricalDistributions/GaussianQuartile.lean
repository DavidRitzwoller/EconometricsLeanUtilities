/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianInterval
public import ELU.Probability.GaussianTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The two standard Gaussian quartiles
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

theorem strictMono_stdGaussian_cdf : StrictMono (fun x ↦ cdf (gaussianReal 0 1) x) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(gaussian_cdf_deriv x).deriv]
  exact gaussianPDFReal_pos _ _ _ one_ne_zero

theorem exists_stdGaussian_quartile :
    ∃ q : ℝ, 0 < q ∧ cdf (gaussianReal 0 1) q = 3 / 4 := by
  obtain ⟨q,hq,he⟩ := exists_stdGaussian_critical
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact ⟨q, hq, he.trans (by norm_num)⟩

/-- Upper quartile of the standard Gaussian, using the lower generalized inverse. -/
noncomputable def stdGaussianQuartile :=
  sInf {x | 3 / 4 ≤ cdf (gaussianReal 0 1) x}

theorem stdGaussianQuartile_spec :
    0 < stdGaussianQuartile ∧ cdf (gaussianReal 0 1) stdGaussianQuartile = 3 / 4 := by
  obtain ⟨q,hq,he⟩ := exists_stdGaussian_quartile
  have h : IsLeast {x | 3 / 4 ≤ cdf (gaussianReal 0 1) x} q :=
    ⟨he.ge, fun x hx ↦ strictMono_stdGaussian_cdf.le_iff_le.mp (he.le.trans hx)⟩
  rw [stdGaussianQuartile, h.csInf_eq]
  exact ⟨hq, he⟩

theorem stdGaussian_lower_quartile :
    cdf (gaussianReal 0 1) (-stdGaussianQuartile) = 1 / 4 := by
  rw [stdGaussian_cdf_neg, stdGaussianQuartile_spec.2]
  norm_num

end ELU
