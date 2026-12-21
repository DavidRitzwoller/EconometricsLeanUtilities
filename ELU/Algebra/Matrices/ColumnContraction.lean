/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianFunctional
public import ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw
import Mathlib.Tactic.Ring

/-!
# Even functions of Gaussian columns with a common covariance

Use a common square root of the row covariance on both standard
vectors. Its kernel can be nontrivial.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix MatrixOrder
namespace ELU
variable {I J Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {G : Matrix J J ℝ} {M : Matrix I I ℝ}

theorem GaussianArray.standard_columns [Finite J] [DecidableEq I] (h : GaussianArray μ X 1 G)
    (hx : Measurable X) (j k : J) (hj : G j j = 1) (hk : G k k = 1)
    (he : G k j = G j k) :
    StandardCoupling μ (fun ω ↦ X ω j) (fun ω ↦ X ω k)
      (diagonal fun _ : I ↦ G j k) := by
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  let F : I ⊕ I → J × I := Sum.elim (fun i ↦ (j,i)) (fun i ↦ (k,i))
  have hp := h.vector.restrict F
  have hc : (Matrix.of fun p q : J × I ↦ (1 : Matrix I I ℝ) p.2 q.2 * G p.1 q.1).submatrix
      F F = fromBlocks 1 (diagonal fun _ : I ↦ G j k) (diagonal fun _ : I ↦ G j k)ᵀ 1 := by
    ext (i|i) (l|l) <;> simp [F, hj, hk, he, Matrix.one_apply, diagonal_apply, ite_mul]
  rw [hc] at hp
  have hf : (fun ω p ↦ X ω (F p).1 (F p).2) =
      fun ω ↦ Sum.elim (X ω j) (X ω k) := by
    funext ω p
    cases p <;> rfl
  rw [hf] at hp
  exact hp

theorem euclideanBound_diagonal_scalar [DecidableEq I] (r : ℝ) :
    EuclideanBound (diagonal fun _ : I ↦ r) |r| := by
  intro z
  simp [mulVec_diagonal, mul_pow, mul_sum]

open scoped Classical in
/-- Use the squared column correlation as contraction factor. -/
theorem GaussianArray.column_functional [Finite J]
    (h : GaussianArray μ X M G)
    (hm : M.PosSemidef) (hg : G.PosSemidef) (j k : J) (hj : G j j = 1) (hk : G k k = 1)
    {f g : (I → ℝ) → ℝ} {a b : ℝ} (hf : Measurable f) (hv : Measurable g)
    (he : ∀ x, f (-x) = f x)
    (h1 : SecondBound (whiteGaussian I) (fun z ↦ f (CFC.sqrt M *ᵥ z)) a)
    (h2 : SecondBound (whiteGaussian I) (fun z ↦ g (CFC.sqrt M *ᵥ z)) b) :
    |cov[fun ω ↦ f (X ω j), fun ω ↦ g (X ω k); μ]| ≤ G j k ^ 2 * a * b := by
  classical
  let := Fintype.ofFinite J
  let S := CFC.sqrt M
  have hs : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hr : Sᵀ = S := by simpa [IsHermitian] using hs.isHermitian
  have hh := (gaussianArray_sample I hg).transpose
  have hz := hh.rows S
  rw [Matrix.mul_one, hr, show S * S = M from CFC.sqrt_mul_sqrt_self M hm.nonneg] at hz
  let u := fun z : J → I → ℝ ↦ f (z j)
  let v := fun z : J → I → ℝ ↦ g (z k)
  have hu : Measurable u := hf.comp (measurable_pi_apply j)
  have hw : Measurable v := hv.comp (measurable_pi_apply k)
  rw [← covariance_map_fun (X := u) (Y := v) hu.aestronglyMeasurable
    hw.aestronglyMeasurable h.joint.aemeasurable, (h.identDistrib hz).map_eq,
    covariance_map_fun hu.aestronglyMeasurable hw.aestronglyMeasurable hz.joint.aemeasurable]
  have hx : Measurable (arraySample I G) := measurable_arrayFactor I _
  have ht := hh.standard_columns (by fun_prop) j k hj hk (hg.1.apply j k)
  have hb := ht.functional_bound h1 h2 (Or.inl (fun x ↦ by rw [mulVec_neg, he]))
    (abs_nonneg _) (euclideanBound_diagonal_scalar _)
  rw [sq_abs] at hb
  exact hb

end ELU
