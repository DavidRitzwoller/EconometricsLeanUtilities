/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.ResidualDirection
public import ELU.Algebra.Projections.DirectionNorm
public import ELU.Probability.Moments.ThreeProductBound
import Mathlib.Tactic.Ring

/-!
# Moments of the covariance change under projection off a Gaussian vector

Use the normalized linear form bound on the two mixed terms and the
quadratic term. The estimate is uniform in the two coordinate indices.
-/

@[expose] public section
open Matrix MeasureTheory Real Finset
open scoped Matrix ENNReal
namespace ELU

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Fin n → ℝ} {A P : Matrix (Fin n) (Fin n) ℝ} {c C K : ℝ}

/-- Entrywise change after applying the residual projection. -/
noncomputable def residualChange (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (i k : Fin n) : ℝ :=
  let L := Matrix.of (residualWeight x)
  (L * A * Lᵀ) i k - A i k

theorem measurable_residualChange (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    Measurable (fun x ↦ residualChange A x i k) := by
  simp only [residualChange, congruence_apply, Matrix.of_apply, residualWeight]
  fun_prop

/-- Projecting off a centered Gaussian changes each entry by at most
twelve times the order index times the spectral upper bound and diagonal
bound, divided by the dimension and the lower bound. -/
theorem GaussianVector.residual_moment (h : GaussianVector μ X A)
    (ha : A.PosSemidef) (hz : ∀ i, ∑ j, A i j = 0)
    (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i)
    (hap : A * P = A) (hc : 0 < c)
    (hl : ∀ z, c * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ (A *ᵥ z))
    (hC : 0 ≤ C) (he : ∀ i, ha.1.eigenvalues i ≤ C)
    (hQ : ∀ z, |z ⬝ᵥ (A *ᵥ z)| ≤ C * (∑ l, z l ^ 2))
    (hd : ∀ i, A i i ≤ K) (i k : Fin n) {q : ℕ} (hq : 0 < q) :
    let Z := fun ω ↦ residualChange A (X ω) i k
    AllMoments μ Z ∧ lpNorm Z (2 * q) μ ≤ 12 * C * K * q / (∑ l, P l l) / c := by
  have := h.joint.isProbabilityMeasure
  have hm := h.joint.aemeasurable
  have hu := allMoments_unitDirection hm
  have hv (j : Fin n) : AllMoments μ (fun ω ↦ (A *ᵥ unitDirection (X ω)) j) :=
    allMoments_dotProduct hu (A j)
  have hZ := ((measurable_residualChange A i k).comp_aemeasurable hm).aestronglyMeasurable
  have hb (j) := h.direction_coord_norm ha hs hp ht hap hc hl hC he j (hd j)
    (show 0 < 2 * q by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hb
  have hp1 : (1 : ℝ≥0∞) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
  have hpt : (2 : ℝ≥0∞) * q ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have hz' := three_product_bound (hu i) (hu k) (hv i) (hv k) hZ
    (fun ω ↦ residual_congruence_unit_le ha.1 hz (X ω) (hQ _) i k)
    hp1 hpt hC (hb i).1 (hb k).1 (hb i).2 (hb k).2
  refine ⟨hz'.1, hz'.2.trans_eq ?_⟩
  have hk := (ha.diag_nonneg (i := i)).trans (hd i)
  rw [Real.sq_sqrt (by positivity)]
  ring

end ELU
