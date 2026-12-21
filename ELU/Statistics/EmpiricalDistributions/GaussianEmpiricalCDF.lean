/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.SparseEmpiricalCDF
public import ELU.Probability.Gaussian.Arrays.GaussianBlocks

/-!
# Empirical distributions of functions of Gaussian row inner products
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
  [Nonempty I] [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ} {s : ℕ}

/-- Only the four cross covariances enter the independence step. -/
theorem GaussianArray.variance_gram_empiricalCDF (h : GaussianArray μ X A B)
    (hm : Measurable X) (hs : ∀ i, #{j | j ≠ i ∧ A i j ≠ 0} ≤ s)
    {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    Var[fun ω ↦ empiricalCDF (fun p : I × I ↦ f (∑ a, X ω a p.1 * X ω a p.2)) x; μ] ≤
      4 * ((s : ℝ) + 1) / Fintype.card I := by
  refine empiricalCDF_variance_bound (fun i j ↦ A i j) hs (fun p ↦ hf.comp ?_) ?_ x
  · fun_prop
  · intro i j k l hik hil hjk hjl
    exact (h.indep_gram i j k l hik hil hjk hjl).comp hf hf

end ELU
