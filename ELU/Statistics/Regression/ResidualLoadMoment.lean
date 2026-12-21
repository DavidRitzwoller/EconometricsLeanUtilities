/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.ResidualLoad
public import ELU.Algebra.Projections.DirectionNorm
public import ELU.Probability.Moments.ThreeProductBound
import Mathlib.Tactic.Ring

/-!
# Moments of the local projection bound
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open scoped ENNReal
namespace ELU

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Fin n → ℝ} {A S P : Matrix (Fin n) (Fin n) ℝ} {K L c : ℝ}

/-- The matrix used to form the load can differ from the covariance
of the direction. This permits an uncentered covariance and a
centered Gaussian vector on a subspace. -/
theorem GaussianVector.residualLoad_moment (h : GaussianVector μ X A)
    (ha : A.PosSemidef) (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i)
    (hap : A * P = A) (hc : 0 < c)
    (hl : ∀ z, c * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ (A *ᵥ z))
    (i : Fin n) (hk : A i i ≤ K) (hu : S i ⬝ᵥ (A *ᵥ S i) ≤ L)
    {q : ℕ} (hq : 0 < q) :
    let Z := fun ω ↦ residualLoad S (X ω) i
    AllMoments μ Z ∧ lpNorm Z (2 * q) μ ≤
      1 / (n : ℝ) + 4 * (K + L) * q / (∑ j, P j j) / c := by
  have := h.joint.isProbabilityMeasure
  have hx := allMoments_unitDirection h.joint.aemeasurable
  have hy : AllMoments μ (fun ω ↦ (S *ᵥ unitDirection (X ω)) i) :=
    allMoments_dotProduct hx (S i)
  have hab := (allMoments_const (μ := μ) (1 / (n : ℝ))).add ((hx i).pow 2)
  have hq1 : (1 : ℝ≥0∞) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
  have hqt : (2 : ℝ≥0∞) * q ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have h0 : lpNorm (fun _ ↦ 1 / (n : ℝ)) (2 * q) μ ≤ 1 / (n : ℝ) := by
    rw [lpNorm_const (zero_lt_one.trans_le hq1).ne' (NeZero.ne μ)]
    simp
  have hv (v : Fin n → ℝ) (R : ℝ) (hR : v ⬝ᵥ (A *ᵥ v) ≤ R) :
      lpNorm (fun ω ↦ (v ⬝ᵥ unitDirection (X ω)) ^ 2) (2 * q) μ ≤
        R * (2 * (2 * q) / ∑ j, P j j) / c := by
    have hm := allMoments_dotProduct hx v
    have h1 := h.direction_norm_le ha hs hp ht hap hc hl v hR (show 0 < 2 * q by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 := hm.lpNorm_abs_mul hm hqt h1 h1
    have h3 : 0 ≤ R := le_trans (by simpa using ha.dotProduct_mulVec_nonneg v) hR
    simp_rw [← sq, abs_of_nonneg (sq_nonneg (_ : ℝ))] at h2
    rw [Real.sq_sqrt (by positivity)] at h2
    exact h2
  have h₁ := hv (Pi.single i 1) K (by simpa [single_dotProduct] using hk)
  simp only [single_dotProduct, one_mul] at h₁
  refine ⟨hab.add (hy.pow 2), (lpNorm_add_le (hab _ hqt) hq1).trans
    ((add_le_add ((lpNorm_add_le (memLp_const _) hq1).trans (add_le_add h0 h₁))
      (hv (S i) L hu)).trans_eq ?_)⟩
  ring

end ELU
