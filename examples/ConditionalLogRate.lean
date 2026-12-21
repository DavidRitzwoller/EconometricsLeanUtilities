import ELU.Asymptotics.ModerateDeviations.ConditionalLogRate
import ELU.Asymptotics.ModerateDeviations.ModerateAbsolute
import ELU.Probability.Gaussian.Arrays.GaussianPairProduct
import ELU.Probability.Gaussian.GramMatrices.GramCenterBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open ELU Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace BoundedGaussianShift

-- At four equal weights the Cauchy–Schwarz bound yields the explicit
-- scale 1/2 in the comparison to the reference value 1.
example {ρ v L : ℝ} (hv : 0 ≤ v) (hL : 0 < L) (hr : |ρ| ≤ v * L) :
    |gramCenter (fun _ : Fin 4 ↦ 1) 1 ρ / √L| ≤ √(4 * v ^ 2 * L) * (2 / 4) := by
  have ht := gramCenter_relative_le (fun _ : Fin 4 ↦ 1) hv hL zero_lt_one
    (K := 1) (ρ := ρ) (by simpa using hr) 1
  norm_num at ht
  rw [show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at ht
  exact ht

-- A standard Gaussian has an exactly quadratic log moment transform.
theorem signed {T : Type*} {l : Filter T} {u : T → ℝ} (hu : Tendsto u l atTop) :
    ModerateTails l (fun _ ↦ standardPair) (fun _ ↦ Prod.snd) u := by
  refine moderateTails_of_scaled hu (fun _ ↦ measurable_snd.aemeasurable) ?_
  refine scaledCgf_of_cubic (a := fun _ ↦ 0) (C := 0) zero_lt_one hu
    (by simp [tendsto_const_nhds]) ?_
  have he : IdentDistrib id Prod.snd (gaussianReal 0 1) standardPair :=
    HasLaw.id.identDistrib measurePreserving_snd.hasLaw
  refine Eventually.of_forall fun _ t _ ↦ ?_
  have hc : CubicCgf (gaussianReal 0 1) id |t| 0 := by
    intro s _
    refine ⟨integrable_exp_mul_gaussianReal _, ?_⟩
    rw [cgf_gaussianReal HasLaw.id]
    simp
  simpa using hc.identDistrib he t le_rfl

theorem shifted {T : Type*} {l : Filter T} {v : T → ℝ} {d : T → ℕ}
    (hv : Tendsto v l atTop) (hd : Tendsto (fun z ↦ v z / d z) l (𝓝 0))
    (m : T → ℝ) (hm : ∀ z, |m z| ≤ 1) :
    LogRate l (fun z ↦ standardPair.real {ω | √(v z) ≤ |m z + ω.2|}) v (1 ^ 2 / 2) := by
  refine logRate_abs_of_moderate (Ω := fun _ ↦ ℝ × ℝ) (μ := fun _ ↦ standardPair)
    (d := d) (X := fun z ω ↦ m z + ω.2)
    (s := fun _ ↦ 1) (σ := fun _ ↦ 1) (m := m) (τ := fun z ↦ √(v z))
    hv hd zero_lt_one (Eventually.of_forall fun _ ↦ zero_lt_one)
    (Eventually.of_forall fun _ ↦ zero_lt_one) ?_ ?_ ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with z hz
    rw [one_mul, div_self (Real.sqrt_pos.mpr hz).ne']
  · refine squeeze_zero_norm (fun z ↦ ?_) ((Real.tendsto_sqrt_atTop.comp hv).const_div_atTop 1)
    rw [one_mul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hm z) (sqrt_nonneg _)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l))
  · intro u hu _
    simpa using signed hu

-- Independent standard Gaussians give a bounded, random location shift
-- sin Z in the absolute tail of W. Remove the conditioning on Z.
example :
    LogRate atTop
      (fun n : ℕ ↦ standardPair.real {z | √(log (n : ℝ)) ≤ |sin z.1 + z.2|})
      (fun n ↦ log (n : ℝ)) (1 ^ 2 / 2) := by
  let G := fun _ : ℕ ↦ (Set.univ : Set ℝ)
  let T := Σ n : ℕ, G n
  let l := (atTop : Filter ℕ).comap (fun z : T ↦ z.1)
  let v := fun z : T ↦ log (z.1 : ℝ)
  have hn : Tendsto (fun z : T ↦ (z.1 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_comap
  have hv : Tendsto v l atTop := tendsto_log_atTop.comp hn
  have hd : Tendsto (fun z : T ↦ v z / z.1) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  refine logRate_of_indep_sections (μ := fun _ ↦ standardPair) (X := fun _ ↦ Prod.fst)
    (Y := fun _ ↦ Prod.snd) (G := G) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    (fun _ ↦ measurable_fst.aemeasurable) (fun _ ↦ measurable_snd.aemeasurable)
    (fun _ ↦ indepFun_prod measurable_id measurable_id)
    (fun n z ↦ √(log (n : ℝ)) ≤ |sin z.1 + z.2|)
    (fun _ ↦ measurableSet_le measurable_const (by fun_prop))
    (fun _ ↦ MeasurableSet.univ) ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    simp [G, (exp_pos _).le]
  · exact shifted hv hd (fun z ↦ sin z.2.val) (fun _ ↦ abs_sin_le_one _)

end BoundedGaussianShift
