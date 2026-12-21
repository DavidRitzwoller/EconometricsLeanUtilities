/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moments of a linear permutation statistic

Exchange two positions in a uniform random permutation. Testing the
exchange identity against constants, linear and cubic functions yields
the first two moments and a fourth moment estimate.
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {n : ℕ} (a w : Fin n → ℝ)

/-- Linear statistic obtained by permuting the entries of the second vector. -/
noncomputable def permLinear (π : Equiv.Perm (Fin n)) := ∑ i, a i * w (π i)

theorem permLinear_swap (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permLinear a w π - permLinear a w (π * Equiv.swap i j) =
      (a i - a j) * (w (π i) - w (π j)) := by
  by_cases hij : i = j
  · simp [hij,permLinear]
  unfold permLinear
  rw [← sum_sub_distrib]
  have he (k : Fin n) :
      a k * w (π k) - a k * w ((π * Equiv.swap i j) k) =
        (if k = i then a i * (w (π i) - w (π j)) else 0) +
        (if k = j then a j * (w (π j) - w (π i)) else 0) := by
    by_cases hi : k = i
    · simp [hi,hij,mul_sub]
    by_cases hj : k = j
    · simp [hj,Ne.symm hij,mul_sub]
    simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [he,sum_add_distrib]
  simp
  ring

/-- Exchange identity for an arbitrary test function of the permutation. -/
theorem permLinear_exchange (hw : ∑ j, w j = 0) (f : Equiv.Perm (Fin n) → ℝ) :
    (∑ i, ∑ j, ∑ π : Equiv.Perm (Fin n),
      a i * w (π i) * (f π - f (π * Equiv.swap i j))) =
      n * ∑ π, permLinear a w π * f π := by
  have he (i j : Fin n) :
      (∑ π : Equiv.Perm (Fin n), a i * w (π i) * f (π * Equiv.swap i j)) =
      ∑ π : Equiv.Perm (Fin n), a i * w (π j) * f π := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
    intro π
    change _ = a i * w ((π * Equiv.swap i j) j) * f (π * Equiv.swap i j)
    simp
  simp only [mul_sub,sum_sub_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hz (i) : (∑ j, ∑ π : Equiv.Perm (Fin n), a i * w (π j) * f π) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro π _
    rw [← sum_mul,← mul_sum,Equiv.sum_comp π w,hw,mul_zero,zero_mul]
  simp only [hz,sum_const_zero,sub_zero,← mul_sum]
  rw [sum_comm]
  simp only [permLinear,sum_mul]

theorem permLinear_diagonal (i : Fin n) :
    (n : ℝ) * (∑ π : Equiv.Perm (Fin n), w (π i) ^ 2) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ j, w j ^ 2 := by
  have he (j : Fin n) : (∑ π : Equiv.Perm (Fin n), w (π j) ^ 2) =
      ∑ π : Equiv.Perm (Fin n), w (π i) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
    intro π
    change _ = w ((π * Equiv.swap i j) i) ^ 2
    simp
  have h := sum_congr (s₁ := univ) rfl fun j _ ↦ he j
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [← h]
  simp only [Equiv.sum_comp _ (fun j ↦ w j ^ 2),sum_const,card_univ,nsmul_eq_mul]

/-- Exact unnormalized second moment for centered vectors. -/
theorem permLinear_second_sum (ha : ∑ i, a i = 0) (hw : ∑ i, w i = 0) :
    ((n : ℝ) - 1) * (∑ π, permLinear a w π ^ 2) =
      Fintype.card (Equiv.Perm (Fin n)) * (∑ j, w j ^ 2) * ∑ i, a i ^ 2 := by
  have h := permLinear_exchange a w hw (permLinear a w)
  have he (π : Equiv.Perm (Fin n)) (i : Fin n) :
      (∑ j, a i * w (π i) * (permLinear a w π - permLinear a w (π * Equiv.swap i j))) =
        a i ^ 2 * (n * w (π i) ^ 2) + a i * w (π i) * permLinear a w π := by
    simp only [permLinear_swap,← mul_sum]
    have h' (j) : (a i - a j) * (w (π i) - w (π j)) =
        a i * w (π i) - a j * w (π i) - a i * w (π j) + a j * w (π j) := by ring
    simp only [h',sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← sum_mul,← mul_sum,ha,Equiv.sum_comp π w,hw,permLinear]
    ring
  have hf (i) : (∑ j, ∑ π : Equiv.Perm (Fin n),
      a i * w (π i) * (permLinear a w π - permLinear a w (π * Equiv.swap i j))) =
      a i ^ 2 * (Fintype.card (Equiv.Perm (Fin n)) * ∑ j, w j ^ 2) +
        ∑ π : Equiv.Perm (Fin n), a i * w (π i) * permLinear a w π := by
    rw [sum_comm]
    simp only [he,sum_add_distrib,← mul_sum,permLinear_diagonal]
  simp only [hf,sum_add_distrib,← sum_mul] at h
  rw [sum_comm (f := fun i π ↦ a i * w (π i) * permLinear a w π)] at h
  simp only [← sum_mul,← show ∀ π, permLinear a w π = ∑ i, a i * w (π i) from fun _ ↦ rfl,
    ← sq] at h
  linarith only [h]


theorem permLinear_cube_step {K : ℝ} (hb : ∀ i, |w i| ≤ K)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    let x := permLinear a w π
    let y := permLinear a w (π * Equiv.swap i j)
    a i * w (π i) * (x ^ 3 - y ^ 3) ≤
      8 * K ^ 2 * (a i ^ 2 + a j ^ 2) * (x ^ 2 + y ^ 2) := by
  intro x y
  have hk := (abs_nonneg _).trans (hb i)
  have ha : |a i| * |a i - a j| ≤ 2 * (a i ^ 2 + a j ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans ?_
    nlinarith [sq_abs (a i),sq_abs (a j),sq_nonneg (|a i| - |a j|),sq_nonneg (a j)]
  have hw : |w (π i)| * |w (π i) - w (π j)| ≤ 2 * K ^ 2 := by
    refine (mul_le_mul (hb _) ((abs_sub _ _).trans (add_le_add (hb _) (hb _)))
      (abs_nonneg _) hk).trans_eq ?_
    ring
  have hc : |x ^ 2 + x * y + y ^ 2| ≤ 2 * (x ^ 2 + y ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  refine (le_abs_self _).trans ?_
  rw [show x ^ 3 - y ^ 3 = (x-y) * (x ^ 2 + x*y + y ^ 2) by ring,
    show x-y = _ from permLinear_swap a w π i j]
  simp only [abs_mul]
  refine le_trans (le_of_eq ?_) ((mul_le_mul
    (mul_le_mul ha hw (by positivity) (by positivity)) hc (by positivity)
      (by positivity)).trans_eq ?_)
  all_goals ring

/-- Fourth moment controlled by the second moment and the coefficient energy. -/
theorem permLinear_fourth_sum (hn : 0 < n) (hw : ∑ i, w i = 0)
    {K : ℝ} (hb : ∀ i, |w i| ≤ K) :
    (∑ π, permLinear a w π ^ 4) ≤
      32 * K ^ 2 * (∑ i, a i ^ 2) * ∑ π, permLinear a w π ^ 2 := by
  let X := permLinear a w
  let V := ∑ π, X π ^ 2
  have hb' (i j) :
      (∑ π : Equiv.Perm (Fin n), a i * w (π i) * (X π ^ 3 - X (π * Equiv.swap i j) ^ 3)) ≤
      8 * K ^ 2 * (a i ^ 2 + a j ^ 2) * (V + V) := by
    refine (sum_le_sum fun π _ ↦ permLinear_cube_step a w hb π i j).trans_eq ?_
    have he : (∑ π, X (π * Equiv.swap i j) ^ 2) = V :=
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun π ↦ X π ^ 2)
    change (∑ π, 8 * K ^ 2 * (a i ^ 2 + a j ^ 2) *
      (X π ^ 2 + X (π * Equiv.swap i j) ^ 2)) = _
    rw [← mul_sum,sum_add_distrib,he]
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hb' i j
  rw [permLinear_exchange a w hw (fun π ↦ X π ^ 3)] at h
  change (n : ℝ) * (∑ π, X π * X π ^ 3) ≤ _ at h
  simp only [← pow_succ',← sum_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  change (n : ℝ) * (∑ π, X π ^ 4) ≤ (n : ℝ) * (32 * K ^ 2 * (∑ i, a i ^ 2) * V)
  exact h.trans_eq (by ring)

variable [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ν : Measure (Equiv.Perm (Fin n))} [IsProbabilityMeasure ν]

/-- Uniform permutation moments for centered vectors and a bounded second vector. -/
theorem permLinear_moments (hn : 2 ≤ n) (ha : ∑ i, a i = 0) (hw : ∑ i, w i = 0)
    {K : ℝ} (hb : ∀ i, |w i| ≤ K)
    (hu : ∀ π, ν {π} = (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹) :
    (∫ π, permLinear a w π ∂ν) = 0 ∧
    (∫ π, permLinear a w π ^ 2 ∂ν) = (∑ i, w i ^ 2) / (n - 1 : ℝ) * (∑ i, a i ^ 2) ∧
    (∫ π, permLinear a w π ^ 4 ∂ν) ≤ 64 * K ^ 4 * (∑ i, a i ^ 2) ^ 2 := by
  let N := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) - 1 := by linarith
  have hi (f : Equiv.Perm (Fin n) → ℝ) : (∫ π, f π ∂ν) = N⁻¹ * ∑ π, f π := by
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real,hu,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,← mul_sum,N]
  have h₀ := permLinear_exchange a w hw (fun _ ↦ 1)
  simp only [sub_self,mul_zero,sum_const_zero,mul_one] at h₀
  have hz := (mul_eq_zero.mp h₀.symm).resolve_left (by linarith)
  have hs : N⁻¹ * (∑ π, permLinear a w π ^ 2) =
      (∑ i, w i ^ 2) / (n - 1 : ℝ) * (∑ i, a i ^ 2) := by
    have h := permLinear_second_sum a w ha hw
    change _ = N * _ * _ at h
    field_simp
    linarith only [h]
  rw [hi,hi,hi,hz,mul_zero]
  refine ⟨rfl,hs,?_⟩
  refine (mul_le_mul_of_nonneg_left (permLinear_fourth_sum a w (by omega) hw hb)
    (inv_nonneg.mpr hN.le)).trans ?_
  rw [mul_left_comm,hs]
  have hK : (∑ i, w i ^ 2) / (n - 1 : ℝ) ≤ 2 * K ^ 2 := by
    rw [div_le_iff₀ hn']
    refine (sum_le_sum fun i _ ↦ sq_le_sq.mpr ((hb i).trans (le_abs_self K))).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg K)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK
    (show 0 ≤ ∑ i, a i ^ 2 by positivity)) (by positivity :
      0 ≤ 32 * K ^ 2 * ∑ i, a i ^ 2)).trans_eq (by ring)

end ELU
