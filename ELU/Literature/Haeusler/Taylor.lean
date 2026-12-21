/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Blocks
public import ELU.Probability.GaussianVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized third moments in Haeusler's replacement argument

For p = 2 the fourth-moment budget pays for the entire Gaussian
comparison term. Only the original jumps need localization.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω} {v d : ℝ}

/-- Cubic envelope at the normalized distance and variance of one replacement. -/
noncomputable def localizedThird (z : ℝ × ℝ) (y : ℝ) :=
  24 / (1 + (z.1 / Real.sqrt z.2)^2) * |y / Real.sqrt z.2|^3

/-- The split in (2.17). The reference distance b can be chosen at the
start of a variance block. Equality goes to the far event. -/
theorem localizedThird_split (z : ℝ × ℝ) (b y : ℝ) :
    localizedThird z y ≤
      (if 2 * |b-z.1| < |b| then 96 / (1 + (b / Real.sqrt z.2)^2) else 24) *
        |y / Real.sqrt z.2|^3 := by
  unfold localizedThird
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split
  next h =>
    have he : |b| ≤ 2 * |z.1| := by linarith [abs_sub_abs_le_abs_sub b z.1]
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow, sq_abs] at hs
    rw [div_le_div_iff₀ (by positivity) (by positivity), div_pow, div_pow]
    linarith only [div_le_div_of_nonneg_right hs (sq_nonneg (Real.sqrt z.2)),
      show (2:ℝ)^2*z.1^2 / (Real.sqrt z.2)^2 = 4*(z.1^2 / (Real.sqrt z.2)^2) by ring]
  next =>
    exact div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))

/-- The actual increment has a bounded, measurable cubic envelope. -/
theorem localizedThird_integrable (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ) (i : Fin n) :
    Integrable (fun w ↦ localizedThird (replacementState μ X F v d x i w)
      (X i w / Real.sqrt v)) μ := by
  have hw : Measurable (replacementState μ X F v d x i) := by
    refine Measurable.prodMk (measurable_const.sub
      ((Finset.measurable_sum _ fun j _ ↦ row.measurable j).div_const _))
      (((measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
        (stronglyMeasurable_condExp.measurable.mono (row.history.le j) le_rfl))).div_const
          _).add measurable_const)
  have hx := row.measurable i
  apply (integrable_const (24 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold localizedThird
    fun_prop
  filter_upwards [replacement_scale hv row hq x] with w h
  let z := replacementState μ X F v d x i w
  have ht : 0 < z.2 := lt_of_lt_of_le (by positivity : 0 < 3*d^2) (h i).1
  have hy : |X i w / Real.sqrt v / Real.sqrt z.2| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr ht)]
    exact (div_le_one (Real.sqrt_pos.mpr ht)).mpr (h i).2
  rw [Real.norm_eq_abs, localizedThird, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hy)).trans
    (div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _)))

omit [IsProbabilityMeasure μ] in
/-- One replacement, with a deterministic coefficient on the squared
conditional variance. This includes degenerate Gaussian replacements. -/
theorem replacementError_taylor (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ) (i : Fin n) :
    ∀ᵐ w ∂μ, |replacementError μ X F v d x (gaussianLinear (3*d^2))
      (gaussianQuadratic (3*d^2)) i w| ≤
      localizedThird (replacementState μ X F v d x i w) (X i w / Real.sqrt v) +
      12 / ((3*d^2)^2 * v^2) * (μ[X i ^ 2 | F i] w)^2 := by
  have ha : ∀ᵐ w ∂μ, 0 ≤ μ[X i ^ 2 | F i] w :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [replacement_scale hv row hq x, ha] with w h hw
  let z := replacementState μ X F v d x i w
  have hr : 0 < 3*d^2 := by positivity
  have ht : 0 < z.2 := hr.trans_le (h i).1
  unfold replacementError
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact gaussianResidual_local ht (h i).1 (h i).2
      (by linarith [abs_nonneg (z.1 / Real.sqrt z.2)] : |z.1 / Real.sqrt z.2| ≤
        2 * |z.1 / Real.sqrt z.2|)
  · apply le_trans (integral_gaussianResidual_bound ht (h i).1 (div_nonneg hw hv.le) z.1 _)
    apply le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12) (pow_pos hr 2)
        (pow_le_pow_left₀ hr.le (h i).1 2)) (sq_nonneg _))
    exact le_of_eq (by ring)

/-- The Gaussian part costs at most 32d after summation. Only the localized
absolute third moments of the actual increments remain. -/
theorem haeusler_taylor_bound (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v)
    (cost : incrementFourth μ X ≤ 24 * d ^ 5 * v ^ 2) (x : ℝ) :
    |∑ i, ∫ w, replacementError μ X F v d x (gaussianLinear (3*d^2))
      (gaussianQuadratic (3*d^2)) i w ∂μ| ≤
      (∑ i, ∫ w, localizedThird (replacementState μ X F v d x i w)
        (X i w / Real.sqrt v) ∂μ) + 32*d := by
  let C := 12 / ((3*d^2)^2 * v^2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hb : C * incrementFourth μ X ≤ 32*d := by
    apply le_trans (mul_le_mul_of_nonneg_left cost hc)
    unfold C
    exact le_of_eq (by field_simp; ring)
  apply le_trans _ (add_le_add le_rfl hb)
  unfold incrementFourth
  rw [mul_sum, ← sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hi := localizedThird_integrable hv hd row hq x i
  have hj : Integrable (fun w ↦ C * (μ[X i ^ 2 | F i] w)^2) μ :=
    ((row.fourth i).condExp one_le_two).integrable_sq.const_mul _
  have he : (∫ w, (μ[X i ^ 2 | F i] w)^2 ∂μ) ≤ ∫ w, (X i w ^ 2)^2 ∂μ := by
    have e := integral_sq_sub_eq_condexp_decomposition μ (row.history.le i) _ (row.fourth i) 0
    simp only [sub_zero, Pi.pow_apply] at e
    exact (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq e.symm
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hc))
  rw [← integral_const_mul, ← integral_add hi hj, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.add hj)
  simpa only [Real.norm_eq_abs, Pi.add_apply, C] using replacementError_taylor hv hd row hq x i

/-- The remaining spatial localization estimate. It involves neither
auxiliary Gaussian variables nor unknown Taylor coefficients. -/
def HaeuslerLocalized (A : Type*) [MeasurableSpace A] (K : ℝ) : Prop :=
  ∀ (ρ : Measure A) [IsProbabilityMeasure ρ] (n : ℕ) (_ : 0 < n)
    (Z : Fin n → A → ℝ) (J : Fin n → MeasurableSpace A),
    ∀ v d : ℝ, 0 < v → 0 < d → d < 1 →
    BoundedDifferences ρ Z J (d * Real.sqrt v) →
    (∀ᵐ z ∂ρ, predictableTotal ρ Z J z = v) →
    incrementFourth ρ Z ≤ 24 * d ^ 5 * v ^ 2 →
    let S := fun z ↦ (∑ i, Z i z) / Real.sqrt v
    let D := ⨆ y : ℝ, |cdf (ρ.map S) y - cdf (gaussianReal 0 1) y|
    ∀ x : ℝ, (∑ i, ∫ z, localizedThird (replacementState ρ Z J v d x i z)
      (Z i z / Real.sqrt v) ∂ρ)^4 ≤ K * (D^3*d + d^4)

/-- Supply the actual Taylor coefficients to the replacement argument. -/
theorem haeusler_remainders_of_localized {K : ℝ} (hk : 0 ≤ K) (h : HaeuslerLocalized Ω K) :
    HaeuslerRemainders Ω (64^4 + 16*K) := by
  intro ρ hρ n hn Z J v d hv hd hd1 row hq cost S D x
  have hr : 0 < 3*d^2 := by positivity
  refine ⟨_,_,gaussianLinear_bounded hr,gaussianQuadratic_bounded hr,?_⟩
  have hb := haeusler_taylor_bound hv hd row hq cost x
  let A := ∑ i, ∫ z, localizedThird (replacementState ρ Z J v d x i z)
    (Z i z / Real.sqrt v) ∂ρ
  have ha : A^4 ≤ K * (D^3*d + d^4) := h ρ n hn Z J v d hv hd hd1 row hq cost x
  have hp : 0 ≤ D := by
    let E := fun y ↦ |cdf (ρ.map S) y - cdf (gaussianReal 0 1) y|
    exact (abs_nonneg _).trans (le_ciSup (f := E)
      ⟨1,by rintro _ ⟨z,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ 0)
  rw [add_mul]
  rcases le_total A (32*d) with hl | hl
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (hb.trans
      (show A + 32*d ≤ 64*d by linarith)) 4)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (hb.trans
      (show A + 32*d ≤ 2*A by linarith)) 4)
    rw [mul_pow, mul_assoc]
    norm_num
    linarith only [ha]

/-- A uniform localized third-moment estimate suffices for the fourth-moment
martingale inequality on arbitrary probability spaces. -/
theorem haeusler_uniform_of_localized
    (he : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerLocalized A K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerFourth A C := by
  obtain ⟨K,hk,h⟩ := he
  exact haeusler_uniform_of_remainders
    ⟨64^4 + 16*K, by positivity, fun A _ ↦ haeusler_remainders_of_localized hk (h A)⟩

end ELU
