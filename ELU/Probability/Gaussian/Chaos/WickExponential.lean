/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianVector
public import ELU.Probability.Gaussian.Chaos.ExponentialTotal
import Mathlib.Tactic.Ring

/-!
# Exponential vectors of a standard Gaussian law
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped RealInnerProductSpace
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} {X : Ω → I → ℝ} {A : Matrix I I ℝ}

theorem GaussianVector.linear_nonneg (h : GaussianVector μ X A) (u : I → ℝ) :
    0 ≤ u ⬝ᵥ (A *ᵥ u) := by
  let L : Matrix Unit I ℝ := Matrix.of fun _ ↦ u
  have hp := variance_nonneg (fun ω ↦ (L *ᵥ X ω) ()) μ
  rw [(h.mulVec L).variance, congruence_apply] at hp
  simpa only [L, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hp

/-- The Laplace transform at a vector, including singular covariances. -/
theorem GaussianVector.laplace (h : GaussianVector μ X A) (u : I → ℝ) :
    (∫ ω, exp (u ⬝ᵥ X ω) ∂μ) = exp (u ⬝ᵥ (A *ᵥ u) / 2) := by
  have hm : AEMeasurable (fun ω ↦ u ⬝ᵥ X ω) μ :=
    (show Measurable (fun x ↦ u ⬝ᵥ x) by unfold dotProduct; fun_prop).comp_aemeasurable
      h.joint.aemeasurable
  rw [← integral_map hm measurable_exp.aestronglyMeasurable, h.linear_map]
  simpa [mgf, Real.coe_toNNReal _ (h.linear_nonneg u)] using
    congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (u ⬝ᵥ (A *ᵥ u)).toNNReal)) 1

noncomputable abbrev whiteGaussian (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I ↦ gaussianReal 0 1)

/-- Real generating function for normalized Hermite polynomials. -/
noncomputable def wickExp (t x : I → ℝ) : ℝ := exp (t ⬝ᵥ x - t ⬝ᵥ t / 2)

theorem measurable_wickExp (t : I → ℝ) : Measurable (wickExp t) := by
  unfold wickExp dotProduct
  fun_prop

theorem wickExp_integral (t : I → ℝ) : (∫ x, wickExp t x ∂whiteGaussian I) = 1 := by
  classical
  have hp := (gaussianVector_pi I).laplace t
  simp only [id_eq, Matrix.one_mulVec] at hp
  simp only [wickExp, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, hp, ← Real.exp_add, add_neg_cancel, exp_zero]

theorem wickExp_mul_integral (s t : I → ℝ) :
    (∫ x, wickExp s x * wickExp t x ∂whiteGaussian I) = exp (s ⬝ᵥ t) := by
  classical
  have hp := (gaussianVector_pi I).laplace (s + t)
  simp only [id_eq, Matrix.one_mulVec] at hp
  have he (x : I → ℝ) : wickExp s x * wickExp t x =
      exp ((s + t) ⬝ᵥ x) * exp (-(s ⬝ᵥ s / 2 + t ⬝ᵥ t / 2)) := by
    rw [wickExp, wickExp, ← Real.exp_add, ← Real.exp_add, add_dotProduct]
    congr 1
    ring
  simp only [he]
  rw [integral_mul_const, hp, ← Real.exp_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm t s]
  congr 1
  ring

theorem wickExp_memLp (t : I → ℝ) : MemLp (wickExp t) 2 (whiteGaussian I) := by
  rw [memLp_two_iff_integrable_sq (measurable_wickExp t).aestronglyMeasurable]
  by_contra h
  have he := integral_undef h
  simp only [sq, wickExp_mul_integral] at he
  exact (Real.exp_pos _).ne' he

noncomputable def wickVector (t : I → ℝ) : Lp ℝ 2 (whiteGaussian I) :=
  (wickExp_memLp t).toLp _

theorem wickVector_ae (t : I → ℝ) : wickVector t =ᵐ[whiteGaussian I] wickExp t :=
  (wickExp_memLp t).coeFn_toLp

theorem wickVector_inner (s t : I → ℝ) :
    ⟪wickVector s, wickVector t⟫ = exp (s ⬝ᵥ t) := by
  rw [L2.inner_def, ← wickExp_mul_integral]
  refine integral_congr_ae ?_
  filter_upwards [wickVector_ae s, wickVector_ae t] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

theorem wickVector_total (I : Type*) [Fintype I] :
    (Submodule.span ℝ (Set.range (wickVector (I := I)))).topologicalClosure = ⊤ := by
  classical
  apply exponential_total
  intro L
  let u (i : I) := L (Pi.single i 1)
  have he (x : I → ℝ) : L x = u ⬝ᵥ x := by
    have hx : (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hx, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨u,u ⬝ᵥ u / 2,?_⟩
  simp_rw [he]
  exact wickVector_ae _

end ELU
