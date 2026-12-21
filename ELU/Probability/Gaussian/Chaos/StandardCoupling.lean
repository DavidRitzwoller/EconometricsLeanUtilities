/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Chaos.WickExponential
public import ELU.Algebra.TensorProducts.MatrixContraction
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Gaussian laws with standard marginals
-/

@[expose] public section
open MeasureTheory Real Matrix
namespace ELU

variable {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → I → ℝ} {Y : Ω → J → ℝ} {S : Matrix I J ℝ}

theorem GaussianVector.restrict [Finite I] [Finite J] {A : Matrix I I ℝ}
    (h : GaussianVector μ X A) (f : J → I) :
    GaussianVector μ (fun ω j ↦ X ω (f j)) (A.submatrix f f) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let L : (I → ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (f j)
  exact ⟨h.joint.map L, fun j ↦ h.mean (f j), fun i j ↦ h.cov (f i) (f j)⟩

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Two standard vectors on the same probability space. The full
covariance is allowed to be singular. -/
structure StandardCoupling (μ : Measure Ω) (X : Ω → I → ℝ) (Y : Ω → J → ℝ)
    (S : Matrix I J ℝ) : Prop where
  left : Measurable X
  right : Measurable Y
  pair : GaussianVector μ (fun ω ↦ Sum.elim (X ω) (Y ω)) (fromBlocks 1 S Sᵀ 1)

theorem StandardCoupling.fst (h : StandardCoupling μ X Y S) :
    MeasurePreserving X μ (whiteGaussian I) := by
  have hx : GaussianVector μ X 1 := h.pair.restrict Sum.inl
  exact ⟨h.left, (hx.identDistrib (gaussianVector_pi I)).map_eq.trans Measure.map_id⟩

theorem StandardCoupling.snd (h : StandardCoupling μ X Y S) :
    MeasurePreserving Y μ (whiteGaussian J) := by
  have hy : GaussianVector μ Y 1 := h.pair.restrict Sum.inr
  exact ⟨h.right, (hy.identDistrib (gaussianVector_pi J)).map_eq.trans Measure.map_id⟩

theorem coupling_quadratic (S : Matrix I J ℝ) (s : I → ℝ) (t : J → ℝ) :
    Sum.elim s t ⬝ᵥ (fromBlocks 1 S Sᵀ 1 *ᵥ Sum.elim s t) =
      s ⬝ᵥ s + 2 * (s ⬝ᵥ (S *ᵥ t)) + t ⬝ᵥ t := by
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, one_mulVec, one_mulVec]
  change s ⬝ᵥ (s + S *ᵥ t) + t ⬝ᵥ (Sᵀ *ᵥ s + t) = _
  rw [dotProduct_add, dotProduct_add, dotProduct_transpose_mulVec]
  ring

theorem StandardCoupling.bound (h : StandardCoupling μ X Y S) : EuclideanBound S 1 := by
  intro t
  have hp := h.pair.linear_nonneg (Sum.elim (-(S *ᵥ t)) t)
  rw [coupling_quadratic, neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct] at hp
  rw [one_pow, one_mul]
  simp only [dotProduct] at hp
  simp only [sq]
  linarith

/-- Cross moment of the two Hermite generating functions. -/
theorem StandardCoupling.wick (h : StandardCoupling μ X Y S) (s : I → ℝ) (t : J → ℝ) :
    (∫ ω, wickExp s (X ω) * wickExp t (Y ω) ∂μ) = exp (s ⬝ᵥ (S *ᵥ t)) := by
  have hl := h.pair.laplace (Sum.elim s t)
  simp only [sumElim_dotProduct_sumElim, coupling_quadratic] at hl
  have he (ω : Ω) : wickExp s (X ω) * wickExp t (Y ω) =
      exp (s ⬝ᵥ X ω + t ⬝ᵥ Y ω) * exp (-(s ⬝ᵥ s / 2 + t ⬝ᵥ t / 2)) := by
    rw [wickExp, wickExp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [he]
  rw [integral_mul_const, hl, ← Real.exp_add]
  congr 1
  ring

theorem StandardCoupling.swap (h : StandardCoupling μ X Y S) :
    StandardCoupling μ Y X Sᵀ := by
  refine ⟨h.right, h.left, ?_⟩
  have he : (fromBlocks 1 S Sᵀ 1).submatrix Sum.swap Sum.swap = fromBlocks 1 Sᵀ Sᵀᵀ 1 := by
    ext (i|i) (j|j) <;> rfl
  have hg := h.pair.restrict Sum.swap
  rw [he] at hg
  have hf (ω : Ω) : (fun i ↦ Sum.elim (X ω) (Y ω) (Sum.swap i)) =
      Sum.elim (Y ω) (X ω) := by ext (i|i) <;> rfl
  rw [← funext hf]
  exact hg

theorem standardCoupling_self (I : Type*) [Fintype I] [DecidableEq I] :
    StandardCoupling (whiteGaussian I) id id 1 := by
  refine ⟨measurable_id, measurable_id, ?_⟩
  let e : I ⊕ I → I := Sum.elim id id
  have he : (1 : Matrix I I ℝ).submatrix e e =
      fromBlocks (1 : Matrix I I ℝ) 1 (1 : Matrix I I ℝ)ᵀ 1 := by
    rw [Matrix.transpose_one]
    ext (i|i) (j|j) <;> rfl
  have hg := (gaussianVector_pi I).restrict e
  rw [he] at hg
  have hf (ω : I → ℝ) : (fun i ↦ ω (e i)) = Sum.elim ω ω := by ext (i|i) <;> rfl
  simp only [id_eq] at hg
  rw [funext hf] at hg
  exact hg

end ELU
