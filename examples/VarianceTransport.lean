import ELU.Probability.Gaussian.Likelihood.VarianceTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory ELU Real

-- At log level L, an event of mass at most exp(-L) remains rare if the
-- two variances move in opposite directions at speed at most 1/(16 T).
example {d : ℕ} {A : Set (PairSample d)} (hA : MeasurableSet A)
    {r L : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hs : 16 * r * quadraticLevel d L ≤ 1)
    (hp : varianceProb A 1 1 ≤ exp (-L)) :
    varianceProb A (1 + r) (1 - r) ≤ 2 * exp (-L) * exp 1 := by
  have hu : VarianceStep 1 (1 + r) (2 * r) :=
    varianceStep_of_lower (b := 1 / 2) (by norm_num) (by norm_num) (by linarith)
      (by rw [abs_le]; constructor <;> linarith)
  have hv : VarianceStep 1 (1 - r) (2 * r) :=
    varianceStep_of_lower (b := 1 / 2) (by norm_num) (by norm_num) (by linarith)
      (by rw [abs_le]; constructor <;> linarith)
  have hh := (varianceProb_transport_path hA hu hv hL (Set.right_mem_Icc.mpr zero_le_one)).1
  rw [variancePath_one, variancePath_one] at hh
  refine (le_add_of_nonneg_right (exp_pos _).le).trans (hh.trans ?_)
  exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
