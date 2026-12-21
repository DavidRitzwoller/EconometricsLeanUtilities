/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
public import ELU.Probability.Gaussian.Moments.NormalizedGaussian
public import ELU.Algebra.Projections.SpectralCubic

/-!
# Moment norms of coordinates of a normalized Gaussian

The image under the covariance matrix has the cubic covariance
diagonal as its variance factor.
-/

@[expose] public section
open Matrix MeasureTheory Finset Real
open scoped Matrix
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {P A : Matrix I I ℝ} {c C K : ℝ}

/-- Unit direction coordinates are bounded even if the original
vector has an atom at zero. -/
theorem allMoments_unitDirection [IsFiniteMeasure μ] (hm : AEMeasurable X μ) (i : I) :
    AllMoments μ (fun ω ↦ unitDirection (X ω) i) := by
  have hu := measurable_unitDirection.comp_aemeasurable hm
  refine (allMoments_const 1).of_abs_le
    ((measurable_pi_apply i).comp_aemeasurable hu).aestronglyMeasurable ?_
  filter_upwards with ω
  by_cases hz : X ω = 0
  · simp [hz, unitDirection]
  have hi := single_le_sum (f := fun j ↦ unitDirection (X ω) j * unitDirection (X ω) j)
    (fun j _ ↦ mul_self_nonneg _) (mem_univ i)
  exact le_of_sq_le_sq (by rw [sq_abs, sq, one_pow]; exact hi.trans_eq (unitDirection_sq hz))
    zero_le_one

/-- A real moment norm form of the normalized linear moment bound. -/
theorem GaussianVector.direction_norm_le (h : GaussianVector μ X A)
    (ha : A.PosSemidef) (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i)
    (hap : A * P = A) (hc : 0 < c)
    (hl : ∀ z, c * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ (A *ᵥ z)) (v : I → ℝ)
    (hv : v ⬝ᵥ (A *ᵥ v) ≤ K) {q : ℕ} (hq : 0 < q) :
    lpNorm (fun ω ↦ v ⬝ᵥ unitDirection (X ω)) (2 * q) μ ≤
      √(K * (2 * q / ∑ i, P i i) / c) := by
  have := h.joint.isProbabilityMeasure
  have hm := allMoments_dotProduct (allMoments_unitDirection h.joint.aemeasurable) v
  have hv0 : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using ha.dotProduct_mulVec_nonneg v
  have hk := hv0.trans hv
  apply lpNorm_even_le hm.integrable.aestronglyMeasurable hq (sqrt_nonneg _)
  rw [pow_mul, Real.sq_sqrt (by positivity)]
  exact (h.normalized_linear_moment ha hs hp ht hap hc hl v q).trans (by gcongr)

/-- Simultaneous bounds for a coordinate of the direction and the
same coordinate after multiplication by the covariance. -/
theorem GaussianVector.direction_coord_norm [DecidableEq I] (h : GaussianVector μ X A)
    (ha : A.PosSemidef) (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i)
    (hap : A * P = A) (hc : 0 < c)
    (hl : ∀ z, c * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ (A *ᵥ z))
    (hC : 0 ≤ C) (he : ∀ i, ha.1.eigenvalues i ≤ C)
    (i : I) (hi : A i i ≤ K) {q : ℕ} (hq : 0 < q) :
    let r := √(K * (2 * q / ∑ i, P i i) / c)
    lpNorm (fun ω ↦ unitDirection (X ω) i) (2 * q) μ ≤ r ∧
      lpNorm (fun ω ↦ (A *ᵥ unitDirection (X ω)) i) (2 * q) μ ≤ C * r := by
  constructor
  · simpa only [single_dotProduct, one_mul] using
      h.direction_norm_le ha hs hp ht hap hc hl (Pi.single i 1)
        (K := K) (by simpa [single_dotProduct] using hi) hq
  · have hb : A i ⬝ᵥ (A *ᵥ A i) ≤ C ^ 2 * K := by
      have hh := cubic_diagonal_le ha he i
      rw [congruence_apply] at hh
      convert hh.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg C)) using 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hu := h.direction_norm_le ha hs hp ht hap hc hl (A i) hb hq
    rw [mul_assoc, mul_div_assoc, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hu
    exact hu

end ELU
