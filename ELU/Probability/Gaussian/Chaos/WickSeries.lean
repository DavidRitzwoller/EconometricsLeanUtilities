/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Chaos.DominatedL2
public import ELU.Probability.Gaussian.Chaos.TotalSeries
public import ELU.Probability.Gaussian.Chaos.GaussianCoefficients

/-!
# From an exponential expansion to a signed L² test bound

Use the sum of the three measures to control convergence of test
functions under the two alternatives and the reference law at once.
-/

@[expose] public section
open MeasureTheory Real Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] {μ Q₀ Q₁ : Measure (I → ℝ)}

theorem wickLp_total [IsFiniteMeasure μ] (h : ∀ t, MemLp (wickExp t) 2 μ) :
    (Submodule.span ℝ (Set.range fun t ↦ (h t).toLp _)).topologicalClosure = ⊤ := by
  classical
  apply exponential_total
  intro L
  let u (i : I) := L (Pi.single i 1)
  have he (x : I → ℝ) : L x = u ⬝ᵥ x := by
    have hx : (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hx, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨u, u ⬝ᵥ u / 2, ?_⟩
  simp_rw [he]
  exact (h u).coeFn_toLp

variable [IsFiniteMeasure Q₀] [IsFiniteMeasure Q₁]

theorem wick_series_bound (h₀ : ∀ t, MemLp (wickExp t) 2 Q₀)
    (h₁ : ∀ t, MemLp (wickExp t) 2 Q₁) (g : ℕ → WhiteL2 I →ₗ[ℝ] ℝ) {r : ℝ}
    (h : ∀ t, HasSum (fun j ↦ g j (wickVector t))
      ((∫ x, wickExp t x ∂Q₁) - ∫ x, wickExp t x ∂Q₀))
    (hb : ∀ y a, HasSum (fun j ↦ g j y) a → |a| ≤ r * ‖y‖)
    {f : (I → ℝ) → ℝ} (hf : MemLp f 2 (whiteGaussian I))
    (hf₀ : MemLp f 2 Q₀) (hf₁ : MemLp f 2 Q₁) :
    |(∫ x, f x ∂Q₁) - ∫ x, f x ∂Q₀| ≤ r * ‖hf.toLp f‖ := by
  let ν := whiteGaussian I + Q₀ + Q₁
  have hw : whiteGaussian I ≤ ν := by
    intro S
    simp only [ν, _root_.add_apply]
    exact le_add_right (le_add_right le_rfl)
  have ha : Q₀ ≤ ν := by
    intro S
    simp only [ν, _root_.add_apply]
    exact le_add_right (le_add_left le_rfl)
  have hd : Q₁ ≤ ν := by
    intro S
    simp only [ν, _root_.add_apply]
    exact le_add_left le_rfl
  have hv (t : I → ℝ) : MemLp (wickExp t) 2 ν :=
    ((wickExp_memLp t).add_measure (h₀ t)).add_measure (h₁ t)
  have hm : MemLp f 2 ν := (hf.add_measure hf₀).add_measure hf₁
  have hsub (y : Lp ℝ 2 ν) : (dominatedIntegral hd - dominatedIntegral ha) y =
      dominatedIntegral hd y - dominatedIntegral ha y := rfl
  have hs := total_series_bound (wickLp_total hv)
    (dominatedIntegral hd - dominatedIntegral ha) (dominatedL2 hw) g
    (r := r) (fun t ↦ by
      rw [hsub, dominatedIntegral_toLp, dominatedIntegral_toLp,
        dominatedL2_toLp hw (hv t) (wickExp_memLp t)]
      exact h t) hb (hm.toLp f)
  rwa [hsub, dominatedIntegral_toLp, dominatedIntegral_toLp,
    dominatedL2_toLp hw hm hf] at hs

theorem wick_series_event (h₀ : ∀ t, MemLp (wickExp t) 2 Q₀)
    (h₁ : ∀ t, MemLp (wickExp t) 2 Q₁) (g : ℕ → WhiteL2 I →ₗ[ℝ] ℝ) {r : ℝ}
    (h : ∀ t, HasSum (fun j ↦ g j (wickVector t))
      ((∫ x, wickExp t x ∂Q₁) - ∫ x, wickExp t x ∂Q₀))
    (hb : ∀ y a, HasSum (fun j ↦ g j y) a → |a| ≤ r * ‖y‖)
    (hr : 0 ≤ r) {E : Set (I → ℝ)} (he : MeasurableSet E) :
    |Q₁.real E - Q₀.real E| ≤ r := by
  have hm (ν : Measure (I → ℝ)) [IsFiniteMeasure ν] :
      MemLp (E.indicator 1) 2 ν := (memLp_const (1 : ℝ)).indicator he.nullMeasurableSet
  have hs := wick_series_bound h₀ h₁ g h hb (hm _) (hm _) (hm _)
  rw [integral_indicator_one he, integral_indicator_one he] at hs
  refine hs.trans (mul_le_of_le_one_right hr ?_)
  have hn : ∀ᵐ x ∂whiteGaussian I, ‖((hm (whiteGaussian I)).toLp _) x‖ ≤ (1 : ℝ) := by
    filter_upwards [(hm (whiteGaussian I)).coeFn_toLp] with x hx
    rw [hx]
    by_cases hx' : x ∈ E <;> simp [hx']
  have hu : measureUnivNNReal (whiteGaussian I) = 1 := by
    change ((whiteGaussian I) Set.univ).toNNReal = 1
    simp
  simpa only [hu, NNReal.coe_one, Real.one_rpow, one_mul] using
    Lp.norm_le_of_ae_bound zero_le_one hn

theorem wick_memLp_of_transform (hp : ∀ t, (∫ x, wickExp t x ∂μ) ≠ 0) (t : I → ℝ) :
    MemLp (wickExp t) 2 μ := by
  have hi : Integrable (wickExp (t + t)) μ := by
    by_contra h
    exact hp _ (integral_undef h)
  rw [memLp_two_iff_integrable_sq (measurable_wickExp t).aestronglyMeasurable]
  refine (hi.mul_const (exp (t ⬝ᵥ t))).congr (.of_forall fun x ↦ ?_)
  simp only [wickExp, sq, ← Real.exp_add, add_dotProduct, dotProduct_add]
  congr 1
  ring

end ELU
