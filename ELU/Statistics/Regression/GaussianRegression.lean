/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
import ELU.Literature.Muirhead.Theorem
import Mathlib.Tactic.Ring

/-!
# Regressing Gaussian columns on a distinguished column

The unit diagonal entry permits simple coordinate coefficients. The
separable covariance model is preserved. The whole residual array is
independent of the distinguished column.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω I J K : Type*} [MeasurableSpace Ω]

/-- Schur complement of a single entry equal to one, restricted to selected
indices. The selection may omit columns. -/
noncomputable def residualCov (B : Matrix J J ℝ) (p : J) (f : K → J) : Matrix K K ℝ :=
  Matrix.of fun j l ↦ B (f j) (f l) - B p (f j) * B p (f l)

/-- Population regression on a distinguished column with unit variance factor. -/
noncomputable def regressCols (B : Matrix J J ℝ) (p : J) (f : K → J)
    (x : J → I → ℝ) (j : K) (i : I) : ℝ := x (f j) i - B p (f j) * x p i

/-- Cross-covariances vanish simultaneously for the entire regressor vector.
The covariance of the residuals has the Schur complement as its column factor. -/
theorem GaussianArray.regress [Finite I] [Finite J] [Finite K] {μ : Measure Ω}
    {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (h : GaussianArray μ X A B) (p : J) (f : K → J) (hp : B p p = 1)
    (hs : ∀ j, B (f j) p = B p (f j)) :
    GaussianArray μ (fun ω ↦ regressCols B p f (X ω)) A (residualCov B p f) ∧
      IndepFun (fun ω ↦ regressCols B p f (X ω)) (fun ω ↦ X ω p) μ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  let T : (J → I → ℝ) →L[ℝ] (K × I → ℝ) :=
    ContinuousLinearMap.pi fun q ↦
      (ContinuousLinearMap.proj q.2 : (I → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj (f q.1) : (J → I → ℝ) →L[ℝ] (I → ℝ))
  let S : (J → I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.proj p
  let U : (K × I → ℝ) →L[ℝ] (K → I → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (j, i)
  have hc (q : K × I) (i : I) :
      cov[fun ω ↦ X ω (f q.1) q.2, fun ω ↦ X ω p i; μ] =
        B p (f q.1) * cov[fun ω ↦ X ω p q.2, fun ω ↦ X ω p i; μ] := by
    rw [h.cov, h.cov, hs, hp, mul_one, mul_comm]
  obtain ⟨hg, hi, hm, hv⟩ := muirhead_coordinateRegression Ω (K × I) I μ
    (fun q ω ↦ X ω (f q.1) q.2) (fun i ω ↦ X ω p i) Prod.snd
    (fun q ↦ B p (f q.1)) (h.joint.map (T.prod S)) hc
  refine ⟨⟨hg.map U, ?_, ?_⟩, hi.comp U.measurable measurable_id⟩
  · intro j i
    simpa only [regressCols, h.mean, mul_zero, sub_zero] using hm (j, i)
  · intro j l i k
    have he := hv (j, i) (l, k)
    simp only [h.cov] at he
    unfold regressCols residualCov
    rw [he, Matrix.of_apply]
    ring

end ELU
