/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianAtomless
public import ELU.Statistics.Regression.ResidualProjection
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Nondegenerate contrasts and nonzero residual projection rows

Positive definite covariance makes every nontrivial Gaussian contrast
atomless. For at least three observations, distinct coordinates ensure
that the residual projection has no zero rows.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → I → ℝ}
    {A : Matrix I I ℝ}

/-- Atomlessness of a nonzero Gaussian contrast under positive definiteness. -/
theorem gaussian_ae_contrast_ne [Fintype I] (h : HasGaussianLaw X μ)
    (hc : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] = A i j) (ha : A.PosDef)
    {v : I → ℝ} (hv : v ≠ 0) (a : ℝ) : ∀ᵐ ω ∂μ, v ⬝ᵥ X ω ≠ a := by
  have := h.isProbabilityMeasure
  let L : (I → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ v)
  have hg : HasGaussianLaw (fun ω ↦ v ⬝ᵥ X ω) μ := h.map L
  apply gaussian_ae_ne hg _ a
  have hm (i : I) : MemLp (fun ω ↦ X ω i) 2 μ := (h.eval i).memLp_two
  change 0 < Var[fun ω ↦ ∑ i, v i * X ω i; μ]
  rw [variance_fun_sum_mul (Z := fun i ω ↦ X ω i) hm]
  simp only [hc]
  rw [show (Matrix.of fun i j ↦ A i j) = A from rfl]
  simpa only [star_trivial] using! ha.dotProduct_mulVec_pos hv

/-- Distinct coordinates differ almost surely. The means need not coincide. -/
theorem gaussian_ae_injective [Finite I] (h : HasGaussianLaw X μ)
    (hc : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] = A i j) (ha : A.PosDef) :
    ∀ᵐ ω ∂μ, Function.Injective (X ω) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ᵐ ω ∂μ, ∀ i j, X ω i = X ω j → i = j from this.mono fun _ hω _ _ ↦ hω _ _
  simp only [ae_all_iff]
  intro i j
  by_cases he : i = j
  · exact ae_of_all _ fun _ _ ↦ he
  let v : I → ℝ := Pi.single i 1 - Pi.single j 1
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [v, Pi.single_eq_of_ne he] at this
  filter_upwards [gaussian_ae_contrast_ne h hc ha hv 0] with ω hn
  intro heq
  exact False.elim (hn (by simp [v, sub_dotProduct, heq]))

/-- For at least three distinct observations the centered sum of squares
is positive and no row of the residual projection vanishes. -/
theorem center_projection_nonzero {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    0 < (∑ i, center x i ^ 2) ∧ ∀ i, residualWeight (center x) i ≠ 0 := by
  have he : Function.Injective (center x) := by
    intro i j hij
    exact hx (sub_left_inj.mp hij)
  constructor
  · refine sum_sq_pos_of_ne_zero fun h0 ↦ ?_
    have ht : 1 < #(univ : Finset (Fin n)) := by simp; omega
    obtain ⟨k, _, l, _, hkl⟩ := one_lt_card.mp ht
    exact hkl (he (by rw [h0]; rfl))
  · intro i
    have ht : 1 < #(univ.erase i) := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp ht
    exact residualWeight_ne_zero _ i k l (mem_erase.mp hk).1.symm (mem_erase.mp hl).1.symm
      (he.ne hkl)

end ELU
