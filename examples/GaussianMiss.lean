import ELU.Asymptotics.Rates.GaussianMiss

open ELU MeasureTheory ProbabilityTheory Real

-- A unit signal missed at a threshold at most one half has
-- exponentially small probability when the variance is at most 2/d.
example {d v δ : ℝ} (hd : 0 < d) (hv : v ≤ 2 / d) (hδ : δ ≤ 1 / 2) :
    (gaussianReal 1 v.toNNReal).real {z | |z| < δ} ≤ 2 * exp (-d / 16) := by
  have h := gaussianReal_miss (by positivity : 0 < (2 : ℝ) / d)
    hv (by rw [abs_one]; linarith : 2 * δ ≤ |(1 : ℝ)|)
  rw [gaussianReal_miss_eq] at h
  refine h.trans_eq ?_
  congr 2
  field_simp
  ring

-- A weaker or unknown signal has uniformly small weighted loss.
example {d v δ : ℝ} (hd : 0 < d) (hv : v ≤ 1 / d) (hδ : 0 ≤ δ) (u : ℝ) :
    |u| * (gaussianReal u v.toNNReal).real {z | |z| < δ} ≤ 2 * δ + 4 / √d := by
  have h := gaussianReal_miss_mass (by positivity : 0 < (1 : ℝ) / d) hv hδ u
  rwa [gaussianReal_miss_eq, sqrt_div (by norm_num), sqrt_one, ← mul_div_assoc, mul_one] at h
