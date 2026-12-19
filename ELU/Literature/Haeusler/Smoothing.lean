/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Signs
public import ELU.Probability.ConvolutionSmoothing
public import ELU.Probability.VarianceBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothed Gaussian replacement for a completed row

Haeusler (1988), equations (2.9)–(2.11). The Gaussian comparison is integrated
out at each step. This avoids choosing random intermediate Taylor points.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω} {v d : ℝ}

/-- Sum changes of a functional over successive initial segments. -/
theorem initial_segment_telescope (P : Finset (Fin n) → ℝ) :
    (∑ i, (P (Iic i) - P (Iio i))) = P univ - P ∅ := by
  suffices H : ∀ s : Finset (Fin n), (∀ i ∈ s, ∀ j, j < i → j ∈ s) →
      (∑ i ∈ s, (P (Iic i) - P (Iio i))) = P s - P ∅ from
    H univ (fun _ _ _ _ ↦ mem_univ _)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    intro h
    have e : Iio i = s := by
      ext j
      refine ⟨fun hj ↦ ?_,fun hj ↦ mem_Iio.mpr (hi j hj)⟩
      exact (mem_insert.mp (h i (mem_insert_self _ _) j (mem_Iio.mp hj))).resolve_left
        (ne_of_lt (mem_Iio.mp hj))
    have e' : Iic i = insert i s := by
      rw [← e]
      ext j
      simp [le_iff_eq_or_lt]
    rw [sum_insert (fun h ↦ (hi i h).false),e',e,ih]
    · ring
    · intro j hj l hl
      rw [← e]
      exact mem_Iio.mpr (hl.trans (hi j hj))

/-- Distance to the threshold before i and smoothed variance after i,
both known before the increment is revealed. -/
noncomputable def replacementState (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (v d x : ℝ) (i : Fin n) (w : Ω) : ℝ × ℝ :=
  (x - (∑ j ∈ Iio i, X j w) / Real.sqrt v,
    (v - ∑ j ∈ Iic i, μ[X j ^ 2 | F j] w) / v + 3*d^2)

/-- Difference of the real and Gaussian residuals at one replacement. -/
noncomputable def replacementError (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (v d x : ℝ) (L M : ℝ × ℝ → ℝ) (i : Fin n) (w : Ω) :=
  let z := replacementState μ X F v d x i w
  let R := gaussianResidual z.1 z.2 (L z) (M z)
  R (X i w / Real.sqrt v) - ∫ y, R y ∂gaussianReal 0 (μ[X i ^ 2 | F i] w / v).toNNReal

omit [IsProbabilityMeasure μ] in
/-- Lower bound for the smoothing variance and the normalized jump estimate
from (2.11), with no common null set across different rows required. -/
theorem replacement_scale (hv : 0 < v)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ) :
    ∀ᵐ w ∂μ, ∀ i, 3*d^2 ≤ (replacementState μ X F v d x i w).2 ∧
      |X i w / Real.sqrt v| ≤ Real.sqrt (replacementState μ X F v d x i w).2 := by
  have ha (i) : ∀ᵐ w ∂μ, 0 ≤ μ[X i ^ 2 | F i] w :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [hq,ae_all_iff.mpr ha,ae_all_iff.mpr row.bound] with w hw hp hb
  intro i
  have he : (∑ j ∈ Iic i, μ[X j ^ 2 | F j] w) ≤ v :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hp j)).trans_eq hw
  have hl : 3*d^2 ≤ (replacementState μ X F v d x i w).2 :=
    le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr he) hv.le)
  refine ⟨hl,?_⟩
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hv)]
  refine ((div_le_iff₀ (Real.sqrt_pos.mpr hv)).mpr (hb i)).trans ?_
  exact Real.le_sqrt_of_sq_le ((show d^2 ≤ 3*d^2 by nlinarith [sq_nonneg d]).trans hl)

/-- The signed sum of expected residual differences is exactly the smoothed
CDF error. The linear and quadratic coefficients may be any bounded measurable
functions of the replacement state. -/
theorem haeusler_telescope (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ)
    {L M : ℝ × ℝ → ℝ} (hl : Measurable L ∧ ∃ b, ∀ z, ‖L z‖ ≤ b)
    (hm : Measurable M ∧ ∃ b, ∀ z, ‖M z‖ ≤ b) :
    (∑ i, ∫ w, replacementError μ X F v d x L M i w ∂μ) =
      (∫ w, gaussianHeat (x - (∑ i, X i w) / Real.sqrt v) (3*d^2) ∂μ) -
        gaussianHeat x (1 + 3*d^2) := by
  let a := fun i ↦ μ[X i ^ 2 | F i]
  let S := fun (s : Finset (Fin n)) w ↦ x - (∑ j ∈ s, X j w) / Real.sqrt v
  let T := fun (s : Finset (Fin n)) w ↦ (v - ∑ j ∈ s, a j w) / v + 3*d^2
  let P := fun s w ↦ gaussianHeat (S s w) (T s w)
  have ha (i) : Measurable[F i] (a i) := stronglyMeasurable_condExp.measurable
  have ip (s) : Integrable (P s) μ := by
    have hs : Measurable (S s) := measurable_const.sub
      ((Finset.measurable_sum _ fun i _ ↦ row.measurable i).div_const _)
    have ht : Measurable (T s) := ((measurable_const.sub
      (Finset.measurable_sum _ fun i _ ↦ (ha i).mono (row.history.le i) le_rfl)).div_const
        _).add measurable_const
    have hp : Measurable (P s) := (monotone_cdf _).measurable.comp (hs.div ht.sqrt)
    apply (integrable_const (1 : ℝ)).mono' hp.aestronglyMeasurable
    exact Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ P s w from cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have step (i : Fin n) : (∫ w, replacementError μ X F v d x L M i w ∂μ) =
      (∫ w, P (Iic i) w ∂μ) - ∫ w, P (Iio i) w ∂μ := by
    let W := replacementState μ X F v d x i
    have hw : Measurable[F i] W := by
      refine Measurable.prodMk (measurable_const.sub
        ((Finset.measurable_sum _ fun j hj ↦ row.history.observed j i (mem_Iio.mp hj)).div_const _))
        (((measurable_const.sub (Finset.measurable_sum _ fun j hj ↦
          (ha j).mono (row.history.mono (mem_Iic.mp hj)) le_rfl)).div_const _).add measurable_const)
    have hx : MemLp (X i) 2 μ :=
      (memLp_two_iff_integrable_sq (row.measurable i).aestronglyMeasurable).mpr
        ((row.fourth i).integrable one_le_two)
    have hz : μ[squareInnovation μ X F i | F i] =ᵐ[μ] fun _ ↦ 0 :=
      condexp_sub_condexp (row.history.le i) _ ((row.fourth i).integrable one_le_two)
    obtain ⟨il,el⟩ := predictable_cancel (row.history.le i) hw hl hx (row.centered i)
    obtain ⟨im,em⟩ := predictable_cancel (row.history.le i) hw hm
      (squareInnovation_lp row.fourth i) hz
    have hn : ∀ᵐ w ∂μ, 0 ≤ a i w := condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have e : replacementError μ X F v d x L M i =ᵐ[μ] fun w ↦
        P (Iic i) w - P (Iio i) w - (L (W w) * X i w) / Real.sqrt v -
          (M (W w) * squareInnovation μ X F i w) / v := by
      filter_upwards [hn,replacement_scale hv row hq x] with w hp hs
      have ht : 0 < (W w).2 := lt_of_lt_of_le (by positivity : 0 < 3*d^2) (hs i).1
      have he : Iic i = insert i (Iio i) := by ext j; simp [le_iff_eq_or_lt]
      have es : S (Iic i) w = (W w).1 - X i w / Real.sqrt v := by
        simp only [S,he,sum_insert (show i ∉ Iio i by simp),W,replacementState]
        ring
      have et : T (Iio i) w = (W w).2 + a i w / v := by
        simp only [T,W,replacementState,he,sum_insert (show i ∉ Iio i by simp),a]
        ring
      change gaussianResidual _ _ _ _ _ - (∫ y, gaussianResidual (W w).1 (W w).2
        (L (W w)) (M (W w)) y ∂gaussianReal 0 (a i w / v).toNNReal) = _
      rw [integral_gaussianResidual _ _ _ _ _ ht (div_nonneg hp hv.le)]
      unfold P
      rw [es,et]
      change gaussianResidual (W w).1 (W w).2 (L (W w)) (M (W w)) (X i w / Real.sqrt v) -
        _ = gaussianHeat _ (W w).2 - gaussianHeat (W w).1 _ - _ - _
      simp only [gaussianResidual,div_pow,Real.sq_sqrt hv.le,squareInnovation,Pi.sub_apply,
        Pi.pow_apply,a]
      ring
    rw [integral_congr_ae e]
    have it : Integrable (fun w ↦ P (Iic i) w - P (Iio i) w) μ := (ip _).sub (ip _)
    have iu : Integrable (fun w ↦ P (Iic i) w - P (Iio i) w -
        (L (W w) * X i w) / Real.sqrt v) μ := it.sub (il.div_const _)
    rw [integral_sub iu (im.div_const _),integral_sub it (il.div_const _),
      integral_sub (ip _) (ip _),integral_div,integral_div,el,em,zero_div,zero_div,
      sub_zero,sub_zero]
  simp_rw [step]
  rw [initial_segment_telescope (fun s ↦ ∫ w, P s w ∂μ)]
  have eu : P univ =ᵐ[μ] fun w ↦ gaussianHeat (x - (∑ i, X i w) / Real.sqrt v) (3*d^2) := by
    filter_upwards [hq] with w hw
    simp only [P,S,T,a,show (∑ i, μ[X i ^ 2 | F i] w) = v from hw,sub_self,zero_div,zero_add]
  rw [integral_congr_ae eu]
  simp [P,S,T,div_self hv.ne']


/-- Remaining estimate on the sum of residuals at the balanced scale.
Coefficients can be chosen separately at each threshold. -/
def HaeuslerRemainders (A : Type*) [MeasurableSpace A] (K : ℝ) : Prop :=
  ∀ (ρ : Measure A) [IsProbabilityMeasure ρ] (n : ℕ) (_ : 0 < n)
    (Z : Fin n → A → ℝ) (J : Fin n → MeasurableSpace A),
    ∀ v d : ℝ, 0 < v → 0 < d → d < 1 →
    BoundedDifferences ρ Z J (d * Real.sqrt v) →
    (∀ᵐ z ∂ρ, predictableTotal ρ Z J z = v) →
    incrementFourth ρ Z ≤ 24 * d ^ 5 * v ^ 2 →
    let S := fun z ↦ (∑ i, Z i z) / Real.sqrt v
    let D := ⨆ y : ℝ, |cdf (ρ.map S) y - cdf (gaussianReal 0 1) y|
    ∀ x : ℝ, ∃ L M : ℝ × ℝ → ℝ,
      (Measurable L ∧ ∃ b, ∀ z, ‖L z‖ ≤ b) ∧
      (Measurable M ∧ ∃ b, ∀ z, ‖M z‖ ≤ b) ∧
      |∑ i, ∫ z, replacementError ρ Z J v d x L M i z ∂ρ| ^ 4 ≤ K * (D ^ 3 * d + d ^ 4)

/-- Remove smoothing and absorb the term involving the completed row's
own uniform CDF error. -/
theorem haeusler_jumps_of_remainders {K : ℝ} (hk : 0 ≤ K)
    (hb : HaeuslerRemainders Ω K) : HaeuslerJumps Ω (512*K + 32) := by
  intro μ hμ n hn X F v d hv hd hd1 row hq cost x
  let S := fun w ↦ (∑ i, X i w) / Real.sqrt v
  let E := fun y ↦ |cdf (μ.map S) y - cdf (gaussianReal 0 1) y|
  let D := ⨆ y, E y
  have he (y) : E y ≤ D := le_ciSup (f := E)
    ⟨1,by rintro _ ⟨z,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ y
  refine (he x).trans ?_
  by_contra! h
  have hdD : d < D := by nlinarith only [h,hd,mul_nonneg hk hd.le]
  have hp := hd.trans hdD
  have hs : Measurable S := (Finset.measurable_sum _ fun i _ ↦ row.measurable i).div_const _
  have H : D ≤ 2 * (D/4) + 16*d := by
    apply ciSup_le
    intro y
    refine gaussian_remove_smoothing hs hd ?_ y
    intro t
    obtain ⟨L,M,hl,hm,hr⟩ := hb μ n hn X F v d hv hd hd1 row hq cost t
    rw [haeusler_telescope hv hd row hq t hl hm] at hr
    apply le_of_not_gt
    intro hh
    have p := pow_lt_pow_left₀ hh (by positivity : 0 ≤ D/4) (by decide : (4 : ℕ) ≠ 0)
    have h1 : d ^ 4 ≤ D ^ 3 * d := by
      rw [pow_succ d 3]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hdD.le 3) hd.le
    have h2 : 512*K*d < D := by linarith only [h,hd]
    have h3 : K * (D ^ 3 * d + d ^ 4) ≤ (D/4) ^ 4 := by
      linarith only [mul_le_mul_of_nonneg_left h1 hk,
        mul_lt_mul_of_pos_right h2 (pow_pos hp 3)]
    exact (not_lt_of_ge (hr.trans h3)) p
  nlinarith only [H,h,mul_nonneg hk hd.le]

/-- A uniform estimate for the two residuals suffices for the literature target. -/
theorem haeusler_uniform_of_remainders
    (he : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerRemainders A K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type u) [MeasurableSpace A], HaeuslerFourth A C := by
  obtain ⟨K,hk,h⟩ := he
  have hj (A : Type u) [MeasurableSpace A] : HaeuslerJumps A (512*K + 32) :=
    haeusler_jumps_of_remainders hk (h A)
  refine ⟨_,?_,fun A _ ↦ haeusler_of_jumps (by positivity) hj⟩
  positivity

end ELU
