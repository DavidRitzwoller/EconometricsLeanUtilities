/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.CoordinateEnergy
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Seven-node interpolation by three-color partitions

Colors zero and one are the two distinguished groups. Color two is
the common background. Signed averaging reconstructs every monomial
with at most six additional sites.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent three-color assignments with background probability `t`. -/
noncomputable def colorProb (t : ℝ) (x : Fin 3) := if x = 2 then t else (1-t)/2

/-- Probability of one assignment. -/
noncomputable def weight (t : ℝ) (χ : ι → Fin 3) := ∏ i, colorProb t (χ i)

/-- Endpoint colors are prescribed and the extra sites belong to the background. -/
def Hit (χ : ι → Fin 3) (i j : ι) (s : Finset ι) : Prop :=
  χ i = 0 ∧ χ j = 1 ∧ ∀ l ∈ s, χ l = 2

theorem weight_sum (t : ℝ) : ∑ χ : ι → Fin 3, weight t χ = 1 := by
  have h : ∑ x : Fin 3, colorProb t x = 1 := by
    simp [Fin.sum_univ_succ,colorProb]
    ring
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : ι) x ↦ colorProb t x)]
  simp [h]

open Classical in
theorem hit_weight (t : ℝ) {i j : ι} {s : Finset ι} (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    (∑ χ : ι → Fin 3, if Hit χ i j s then weight t χ else 0) =
      ((1-t)/2)^2 * t^s.card := by
  let P := fun (l : ι) (x : Fin 3) ↦ (l = i → x = 0) ∧ (l = j → x = 1) ∧ (l ∈ s → x = 2)
  let f := fun l x ↦ if P l x then colorProb t x else 0
  have he (χ : ι → Fin 3) : (if Hit χ i j s then weight t χ else 0) = ∏ l, f l (χ l) := by
    by_cases h : Hit χ i j s
    · rw [ite_eq_left h]
      refine prod_congr rfl fun l _ ↦ (ite_eq_left (show P l (χ l) from ?_)).symm
      exact ⟨fun e ↦ e.symm ▸ h.1,fun e ↦ e.symm ▸ h.2.1,h.2.2 l⟩
    rw [ite_eq_right h]
    have hn : ¬ ∀ l, P l (χ l) := fun a ↦ h ⟨(a i).1 rfl,(a j).2.1 rfl,fun l ↦ (a l).2.2⟩
    obtain ⟨l,hl⟩ := not_forall.mp hn
    exact (prod_eq_zero (mem_univ l) (show f l (χ l) = 0 from ite_eq_right hl)).symm
  simp_rw [he]
  rw [← Fintype.prod_sum]
  have ha : (∏ l, ∑ x, f l x) = ∏ l ∈ insert i (insert j s), ∑ x, f l x := by
    symm
    refine prod_subset (subset_univ _) fun l _ hl ↦ ?_
    simp only [mem_insert,not_or] at hl
    simp [f,P,hl.1,hl.2.1,hl.2.2,Fin.sum_univ_succ,colorProb]
    ring
  rw [ha,prod_insert (by simp [hij,hi]),prod_insert hj]
  have hb : (∏ l ∈ s, ∑ x, f l x) = t^s.card := by
    rw [← prod_const]
    refine prod_congr rfl fun l hl ↦ ?_
    have h₁ : l ≠ i := fun e ↦ hi (e ▸ hl)
    have h₂ : l ≠ j := fun e ↦ hj (e ▸ hl)
    simp [f,P,h₁,h₂,hl,colorProb]
  rw [hb]
  simp [f,P,hij,hij.symm,hi,hj,colorProb]
  ring

/-- Lagrange weights for evaluation at one from the nodes `r / 12`. -/
noncomputable def lagrange (r : Fin 7) : ℝ :=
  match r.val with
  | 0 => 462
  | 1 => -3024
  | 2 => 8316
  | 3 => -12320
  | 4 => 10395
  | 5 => -4752
  | _ => 924

/-- Node coefficient after dividing by the two endpoint probabilities. -/
noncomputable def factor (r : Fin 7) := lagrange r / ((1 - (r.val : ℝ)/12)/2)^2

theorem monomial (d : ℕ) (hd : d ≤ 6) :
    (∑ r : Fin 7, factor r * (((1 - (r.val : ℝ)/12)/2)^2 * ((r.val : ℝ)/12)^d)) = 1 := by
  interval_cases d <;> norm_num [Fin.sum_univ_succ,factor,lagrange]

/-- Signed interpolation measure. -/
noncomputable def coefficient (χ : ι → Fin 3) := ∑ r : Fin 7, factor r * weight (r.val/12) χ

open Classical in
theorem hit_coefficient {i j : ι} {s : Finset ι} (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s)
    (hs : s.card ≤ 6) :
    (∑ χ : ι → Fin 3, if Hit χ i j s then coefficient χ else 0) = 1 := by
  simp only [coefficient,← sum_filter]
  rw [sum_comm]
  simp_rw [← mul_sum,sum_filter,hit_weight _ hij hi hj]
  exact monomial _ hs

/-- A universal upper bound for total variation. -/
noncomputable def variation := ∑ r : Fin 7, |factor r|

theorem coefficient_bound : (∑ χ : ι → Fin 3, |coefficient χ|) ≤ variation := by
  refine (sum_le_sum fun χ _ ↦ abs_sum_le_sum_abs (fun r ↦
    factor r * weight (r.val/12) χ) univ).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ ↦ ?_
  have hn (χ : ι → Fin 3) : 0 ≤ weight (r.val/12) χ := by
    refine prod_nonneg fun i _ ↦ ?_
    have h : (r.val : ℝ) ≤ 6 := by exact_mod_cast (show r.val ≤ 6 by omega)
    unfold colorProb
    split <;> linarith [Nat.cast_nonneg (α := ℝ) r.val]
  simp_rw [abs_mul,abs_of_nonneg (hn _),← mul_sum,weight_sum,mul_one]
  exact le_rfl

end ELU.FiniteOrder
