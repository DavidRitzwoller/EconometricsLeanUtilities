/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Inequalities.GeometricMeanExpansion
public import ELU.Algebra.Projections.ProjectionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scale and correlation changes in a two-coordinate block
-/

@[expose] public section
open Real
namespace ELU

variable {x y u v D R r t a b : ℝ}

/-- Change of correlation when the new scale stays away from zero. -/
theorem normalized_covariance_change (ha : 0 < a) (hb : 1 / 2 ≤ b)
    (hr : |r / a| ≤ 1) (ht : |t - r| ≤ R) (hs : |b - a| ≤ 5 * R) :
    |t / b - r / a| ≤ 12 * R := by
  have hp : 0 < b := by linarith
  have he : t / b - r / a = ((t - r) - r / a * (b - a)) / b := by field_simp; ring
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hu := mul_le_mul hr hs (abs_nonneg _) zero_le_one
  have hR := (abs_nonneg _).trans ht
  nlinarith only [hu, ht, mul_le_mul_of_nonneg_left hb hR]

/-- For near-unit initial variances and a small entry change, the sum
of the scale and correlation errors is at most seventeen times the
largest of the three entry changes. -/
theorem scale_correlation_change (hd : D ≤ 1 / 4) (hR : R ≤ 1 / 4)
    (hu : |u - 1| ≤ D) (hv : |v - 1| ≤ D)
    (hxu : |x - u| ≤ R) (hyv : |y - v| ≤ R)
    (hr : |r / √(u * v)| ≤ 1) (ht : |t - r| ≤ R) :
    |√(x * y) - √(u * v)| + |t / √(x * y) - r / √(u * v)| ≤ 17 * R := by
  have h0 := (abs_nonneg _).trans ht
  have ha := geometric_mean_close (by linarith : D ≤ 1 / 2) hu hv
  have hx : |x - 1| ≤ D + R := (abs_sub_le x u 1).trans (by linarith)
  have hy : |y - 1| ≤ D + R := (abs_sub_le y v 1).trans (by linarith)
  have hb := geometric_mean_close (by linarith : D + R ≤ 1 / 2) hx hy
  have hm := geometric_mean_remainder (by linarith : D ≤ 1 / 2) hu hv
    (by linarith [(abs_le.mp hx).1] : 0 ≤ x) (by linarith [(abs_le.mp hy).1] : 0 ≤ y)
    hxu hyv
  have hl : |((x - u) + (y - v)) / 2| ≤ R := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (x - u) (y - v)]
  have hs : |√(x * y) - √(u * v)| ≤ 5 * R := by
    have hh := abs_sub_le (√(x * y) - √(u * v)) (((x - u) + (y - v)) / 2) 0
    rw [sub_zero, sub_zero] at hh
    nlinarith only [hm, hh, hl, mul_le_mul_of_nonneg_right hd h0, mul_le_mul_of_nonneg_right hR h0]
  have hc := normalized_covariance_change (by linarith [(abs_le.mp ha).1] : 0 < √(u * v))
    (by linarith [(abs_le.mp hb).1] : 1 / 2 ≤ √(x * y)) hr ht hs
  linarith only [hc, hs]

end ELU
