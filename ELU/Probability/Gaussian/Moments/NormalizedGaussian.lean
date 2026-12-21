/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.DirectionMomentBound
public import ELU.Algebra.Projections.ProjectedSquareRoot

/-!
# Normalized linear forms of a Gaussian with a lower covariance bound

Compare the normalized vector to the direction of a standard Gaussian
on the support of the covariance.
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped Matrix
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {P A B : Matrix I I ℝ} {c : ℝ}

/-- The normalization costs at most the reciprocal of the lower
quadratic form bound after squaring. -/
theorem unitDirection_linear_sq (hs : Bᵀ = B) (hb : B * P = B) (hc : 0 < c)
    (hl : ∀ z, c * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ ((B * B) *ᵥ z))
    (v z : I → ℝ) (hz : P *ᵥ z ≠ 0) :
    (v ⬝ᵥ unitDirection (B *ᵥ z)) ^ 2 ≤
      ((B *ᵥ v) ⬝ᵥ unitDirection (P *ᵥ z)) ^ 2 / c := by
  have hp : 0 < (P *ᵥ z) ⬝ᵥ (P *ᵥ z) :=
    lt_of_le_of_ne (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  have he : (B *ᵥ v) ⬝ᵥ (P *ᵥ z) = v ⬝ᵥ (B *ᵥ z) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hb,
      dotProduct_comm]
  have hn := hl z
  rw [← symmetric_mulVec_sq hs] at hn
  have ha := (mul_pos hc hp).trans_le hn
  simp only [unitDirection, dotProduct_smul, smul_eq_mul, mul_pow, inv_pow,
    sq_sqrt hp.le, sq_sqrt ha.le, he]
  rw [inv_mul_eq_div, inv_mul_eq_div, div_div, ← mul_comm c]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hn

/-- Even moments of any component of the normalized Gaussian. -/
theorem GaussianVector.normalized_linear_moment (h : GaussianVector μ X A)
    (ha : A.PosSemidef) (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i)
    (hap : A * P = A) (hc : 0 < c)
    (hl : ∀ z, c * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ (A *ᵥ z)) (v : I → ℝ) (q : ℕ) :
    (∫ ω, (v ⬝ᵥ unitDirection (X ω)) ^ (2 * q) ∂μ) ≤
      ((v ⬝ᵥ (A *ᵥ v)) * (2 * q / ∑ i, P i i) / c) ^ q := by
  classical
  obtain ⟨B, -, hbs, hba, hbp⟩ := exists_projected_sqrt ha hap
  let ν := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  have hb := (gaussianVector_pi I).mulVec B
  rw [mul_one, hbs, hba] at hb
  have hg := (gaussianVector_pi I).mulVec P
  rw [mul_one, hs, hp] at hg
  have hu := hg.direction hs hp ht
  have hv := allMoments_dotProduct (allMoments_of_unit hu.meas hu.unit) (B *ᵥ v)
  have hm : Measurable (fun x ↦ (v ⬝ᵥ unitDirection x) ^ (2 * q)) := by
    have hmeas := measurable_unitDirection (I := I)
    unfold dotProduct
    fun_prop
  have he := ((h.identDistrib hb).comp hm).integral_eq
  simp only [Function.comp_def, id_eq] at he
  have hw : P *ᵥ (B *ᵥ v) = B *ᵥ v := by
    have hpb : P * B = B := by simpa [hs, hbs] using congrArg Matrix.transpose hbp
    rw [mulVec_mulVec, hpb]
  rw [he, div_pow]
  calc
    _ ≤ ∫ z, ((B *ᵥ v) ⬝ᵥ unitDirection (P *ᵥ z)) ^ (2 * q) / c ^ q ∂ν := by
      apply integral_mono_of_nonneg _ ((hv.pow (2 * q)).integrable.div_const _)
      · filter_upwards [hg.ae_ne_zero ht] with z hz
        rw [pow_mul, pow_mul, ← div_pow]
        apply pow_le_pow_left₀ (sq_nonneg _)
        exact unitDirection_linear_sq hbs hbp hc (by rw [hba]; exact hl) v z hz
      · filter_upwards with z
        simp only [Pi.zero_apply, pow_mul]
        exact pow_nonneg (sq_nonneg _) _
    _ ≤ _ := by
      rw [integral_div]
      have hi := hg.direction_moment_le hs hp ht (B *ᵥ v) q
      rw [hw, symmetric_mulVec_sq hbs, hba] at hi
      exact div_le_div_of_nonneg_right hi (by positivity)

end ELU
