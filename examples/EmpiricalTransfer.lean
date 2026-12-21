import ELU.Statistics.EmpiricalDistributions.EmpiricalMoments

open ELU Filter ProbabilityTheory Real
open scoped Topology

-- A Gaussian fit transfers from the original family to perturbed data
-- without requiring independence among the observation labels.
example {T : Type*} {I : T → Type*} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    {l : Filter T} {X Y : (t : T) → I t → ℝ} {v : T → ℝ}
    (hv : ∀ᶠ t in l, 0 < v t)
    (ho : ∀ y, Tendsto (fun t ↦ empiricalCDF (Y t) (y * √(v t))) l
      (𝓝 (cdf (gaussianReal 0 1) y)))
    (hm : Tendsto (fun t ↦ empiricalMSE (X t) (Y t) / v t) l (𝓝 0)) :
    Tendsto (fun t ↦ gaussianIQRVariance (X t) / v t) l (𝓝 1) :=
  tendsto_gaussianIQRVariance hv fun y ↦
    tendsto_empiricalCDF_of_mse hv ho hm (gaussian_cdf_deriv y).continuousAt
