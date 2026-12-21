/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
public import ELU.Probability.Gaussian.Arrays.GaussianPairProduct
import Mathlib.Tactic.FieldSimp

/-!
# Centering and scaling an entry of a weighted Gaussian Gram matrix

For independent centered Gaussian columns, each pair of rows yields
independent products with a common bivariate representation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Real
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {G : Ω → Fin d → I → ℝ} {A : Matrix I I ℝ}

/-- Each pair of coordinates in a column has the given covariance submatrix. -/
theorem GaussianArray.pair [Finite I] (h : GaussianArray μ G A 1)
    (j : Fin d) (i k : I) :
    GaussianPair μ (fun ω ↦ G ω j i) (fun ω ↦ G ω j k) (A i i) (A k k) (A i k) := by
  let := Fintype.ofFinite I
  have hv (r : I) : Var[fun ω ↦ G ω j r; μ] = A r r := by
    rw [← covariance_self ((h.joint.eval j).eval r).aemeasurable, h.cov,
      Matrix.one_apply_eq, mul_one]
  exact ⟨(h.joint.eval j).prodMk i k, h.mean j i, h.mean j k, hv i, hv k,
    by rw [h.cov, Matrix.one_apply_eq, mul_one]⟩

/-- Mean of the weighted average, with ψ the product of the two standard
deviations and ρ their correlation. -/
noncomputable def gramCenter (w : Fin d → ℝ) (ψ ρ : ℝ) : ℝ :=
  ψ * ρ * (∑ j, w j) / d

/-- Standard deviation of the weighted average. -/
noncomputable def gramScale (w : Fin d → ℝ) (ψ ρ : ℝ) : ℝ :=
  ψ * √(1 + ρ ^ 2) * √(∑ j, w j ^ 2) / d

/-- A nonzero length gives a nonempty index set. -/
theorem weight_dim_pos {w : Fin d → ℝ} (hw : 0 < ∑ j, w j ^ 2) : 0 < d := by
  by_contra! hd
  have : d = 0 := Nat.eq_zero_of_le_zero hd
  subst d
  simp at hw

/-- Strict positivity of the denominator of the standardized Gram entry. -/
theorem gramScale_pos {w : Fin d → ℝ} {ψ : ℝ} (hψ : 0 < ψ) (hw : 0 < ∑ j, w j ^ 2)
    (ρ : ℝ) : 0 < gramScale w ψ ρ := by
  have := weight_dim_pos hw
  unfold gramScale
  positivity

/-- Exact conversion from a centered and scaled weighted average to a
sum of centered products with normalized weights. -/
theorem standardize_gram {w : Fin d → ℝ} {ψ : ℝ} (hψ : 0 < ψ) (hw : 0 < ∑ j, w j ^ 2)
    (ρ : ℝ) (p : Fin d → ℝ) :
    ((∑ j, w j * p j) / d - gramCenter w ψ ρ) / gramScale w ψ ρ =
      ∑ j, w j / √(∑ l, w l ^ 2) * ((p j / ψ - ρ) / √(1 + ρ ^ 2)) := by
  have := weight_dim_pos hw
  unfold gramCenter gramScale
  rw [← sub_div, mul_sum, ← sum_sub_distrib, Finset.sum_div, Finset.sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- Centered products from distinct columns are independent. -/
theorem GaussianArray.indep_products [Finite I] (h : GaussianArray μ G A 1)
    (i k : I) (ψ ρ : ℝ) :
    iIndepFun (fun j ω ↦ (G ω j i * G ω j k / ψ - ρ) / √(1 + ρ ^ 2)) μ := by
  have hi : iIndepFun (fun j ω ↦ G ω j) μ :=
    GaussianArray.indep_of_diagonal (v := fun _ ↦ 1) h
  exact hi.comp (fun _ z ↦ (z i * z k / ψ - ρ) / √(1 + ρ ^ 2)) (by fun_prop)

end ELU
