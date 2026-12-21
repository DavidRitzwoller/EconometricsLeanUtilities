/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.BlockWhitening
public import ELU.Probability.Gaussian.Comparison.GaussianRowCoupling
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianEventVector
import Mathlib.Tactic.FieldSimp

/-!
# Even events on two groups of Gaussian rows
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open scoped Matrix
namespace ELU

variable {Ω I J K D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Apply the covariance factor to each standard column. -/
noncomputable def restoreRows [Fintype J] (R : Matrix J J ℝ)
    (x : D × J → ℝ) (d : D) : J → ℝ :=
  R *ᵥ fun j ↦ x (d,j)

theorem measurable_restoreRows [Fintype J] (R : Matrix J J ℝ) :
    Measurable (restoreRows (D := D) R) := by
  unfold restoreRows mulVec dotProduct
  fun_prop

theorem restoreRows_neg [Fintype J] (R : Matrix J J ℝ) (x : D × J → ℝ) :
    restoreRows R (-x) = -restoreRows R x := by
  funext d
  exact Matrix.mulVec_neg (fun j ↦ x (d,j)) R

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℝ} {c : ℝ} {f : J → I} {R W : Matrix J J ℝ}

theorem restoreRows_rowVector (hrw : R * W = 1) (x : D → I → ℝ) :
    restoreRows R (rowVector (W * rowSelection f) x) = fun d j ↦ x d (f j) := by
  funext d
  change R *ᵥ ((W * rowSelection f) *ᵥ x d) = _
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hrw, Matrix.one_mul, rowSelection_apply]
  rfl

theorem whiten_selected (hw : W * A.submatrix f f * Wᵀ = 1) :
    (W * rowSelection f) * A * (W * rowSelection f)ᵀ = 1 := by
  rw [transpose_mul, Matrix.mul_assoc W, ← Matrix.mul_assoc _ _ Wᵀ, Matrix.mul_assoc W,
    rowSelection_mul, hw]

variable [Finite D] [DecidableEq D] [Fintype K]
  {X : Ω → D → I → ℝ}

omit [DecidableEq I] [DecidableEq J] in
/-- Whiten each set of distinct rows separately. Overlap between the
sets is allowed. The common number of independent columns does not
enter the contraction bound. -/
theorem GaussianArray.even_rows (h : GaussianArray μ X A 1) (hm : Measurable X)
    (ha : A.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    {g : K → I} (hf : Function.Injective f) (hg : Function.Injective g)
    {U : Set (D → J → ℝ)} {V : Set (D → K → ℝ)}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (he : ∀ x, -x ∈ U ↔ x ∈ U) :
    let P := (fun ω d j ↦ X ω d (f j)) ⁻¹' U
    let Q := (fun ω d k ↦ X ω d (g k)) ⁻¹' V
    |eventCov μ P Q| ≤
      ((∑ j, ∑ k, A (f j) (g k) ^ 2) / c ^ 2) * √(μ.real P) * √(μ.real Q) := by
  classical
  let := Fintype.ofFinite D
  obtain ⟨R,W,hrw,hw,hb⟩ := block_whitening ha hc hl hf
  obtain ⟨T,Z,htz,hz,hd⟩ := block_whitening ha hc hl hg
  have hp := h.rowCoupling hm ha.isHermitian (whiten_selected hw) (whiten_selected hz)
  have hs := (whitened_cross_bound (A := A) (f := f) (g := g) hc hb hd).repeat D
  have hm1 := measurable_restoreRows (D := D) R hu
  have hm2 := measurable_restoreRows (D := D) T hv
  have hr := hp.event_bound hm1 hm2 (fun x ↦ by
    simp only [Set.mem_preimage, restoreRows_neg, he]) (by positivity) hs
  rw [← hp.fst.measureReal_preimage hm1.nullMeasurableSet,
    ← hp.snd.measureReal_preimage hm2.nullMeasurableSet, div_pow,
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)] at hr
  simp only [Set.preimage_preimage, restoreRows_rowVector hrw,
    restoreRows_rowVector htz] at hr
  exact hr

end ELU
