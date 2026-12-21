/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.RegressionCoordinates
public import ELU.Statistics.Regression.BlockResidual
public import ELU.Statistics.Covariance.ResidualGramChange

/-!
# Change in row inner products after regression on a fixed block
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
namespace ELU

variable {Ω I J K : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {μ : Measure Ω} {X : Ω → J → I → ℝ}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {c C L : ℝ}

/-- Size coefficient for the unnormalized inner product change. -/
noncomputable def gramChangeConstant (m : ℕ) (c C : ℝ) : ℝ :=
  ((C / c) ^ 2 + 2) * (m * (2 * (1 + C * (C / c) ^ 2)))

/-- No lower bound is imposed on the correlation of the two rows. They
may even coincide. All block sizes use the same probability estimate. -/
theorem GaussianArray.residual_gram_tail (h : GaussianArray μ X A B)
    (e : K ↪ J) (i k : I) (hi : A i i = 1) (hk : A k k = 1)
    (hb : B.PosDef) (hdiag : ∀ j, B j j = 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : ∀ x : J → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hu : ∀ x : J → ℝ, (∑ j, ∑ l, x j * B j l * x l) ≤ C * ∑ j, x j ^ 2)
    (hL : 0 ≤ L) :
    μ.real {ω | gramChangeConstant (Fintype.card K) c C * L <
      |(∑ j, blockResidual B e (X ω) j i * blockResidual B e (X ω) j k) -
       ∑ j, X ω j i * X ω j k|} ≤ 8 * Fintype.card K * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have hp := blockPredictor_bound hb hc hC e hl hu
  let D := 1 + C * (C / c) ^ 2
  have hv (j : K) : B (e j) (e j) ≤ D := by
    rw [hdiag]
    exact le_add_of_nonneg_right (by positivity)
  have hd : C * (C / c) ^ 2 ≤ D := le_add_of_nonneg_left zero_le_one
  have ht (l : I) (hll : A l l = 1) := (h.transpose.column l hll).regression_coordinates
    e hp hC hu (show 0 < D by unfold D; positivity) hL hv hd
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (ht i hi) (ht k hk)).trans_eq (by ring)))
  intro ω ho
  apply or_iff_not_imp_left.mpr
  intro h1 h2
  obtain ⟨hu',hx⟩ := not_not.mp h1
  obtain ⟨hv',hy⟩ := h2
  have he := residualMap_gram_change hp (x := fun j ↦ X ω j i)
    (y := fun j ↦ X ω j k) hx hy hu' hv'
  exact (not_lt_of_ge (he.trans_eq (show ((C / c) ^ 2 + 2) *
    (Fintype.card K * (2 * D * L)) = gramChangeConstant (Fintype.card K) c C * L by
      unfold gramChangeConstant D; ring))) ho

end ELU
