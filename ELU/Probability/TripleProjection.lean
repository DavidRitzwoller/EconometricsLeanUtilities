/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.UStatistic
public import ELU.Probability.EfronStein
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Directed order-three sums and their pair projection

The conditioning fields omit one coordinate at a time. A residual centered
in every coordinate is orthogonal to every term with a different index set.
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

/-- Ordered triples of distinct indices. -/
def orderedTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

theorem orderedTriples_sum (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ p ∈ orderedTriples n, f p.1 p.2.1 p.2.2) =
      ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0 := by
  rw [orderedTriples, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

theorem orderedTriples_pair (hn : 2 ≤ n) (g : Fin n → Fin n → ℝ) :
    (∑ p ∈ orderedTriples n, g p.2.1 p.2.2) =
      ((n : ℝ) - 2) * ∑ j, ∑ k, if j ≠ k then g j k else 0 := by
  rw [orderedTriples_sum (fun _ j k ↦ g j k), sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : j ≠ k
  · have hc : ((univ.erase j).erase k).card = n - 2 := by
      rw [card_erase_of_mem (by simp [h.symm]), card_erase_of_mem (mem_univ j),
        card_univ, Fintype.card_fin, Nat.sub_sub]
    have he : univ.filter (fun i ↦ i ≠ j ∧ i ≠ k ∧ j ≠ k) =
        (univ.erase j).erase k := by ext; simp [h, and_comm]
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, hc, Nat.cast_sub hn, ite_eq_left h]
    norm_num
  · simp [h]

/-- Conditional centering on the information that omits one site
kills products with functions of the retained coordinates. -/
theorem triple_orthogonal {m : MeasurableSpace Ω} (hle : m ≤ mΩ) {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hm : Measurable[m] g)
    (hz : μ[f | m] =ᵐ[μ] fun _ ↦ 0) :
    (∫ ω, f ω * g ω ∂μ) = 0 := by
  have he := condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable
    (hf.integrable_mul hg) (hf.integrable one_le_two)
  change (∫ ω, (f * g) ω ∂μ) = 0
  rw [← integral_condExp hle, integral_congr_ae he]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with ω hw
  exact (congrArg (· * g ω) hw).trans (zero_mul _)

theorem triple_permutations (p : Fin n × Fin n × Fin n) (hp : p ∈ orderedTriples n) :
    #{q ∈ orderedTriples n | p.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n)) ∧
      p.2.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n)) ∧
      p.2.2 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n))} ≤ 6 := by
    obtain ⟨i,j,k⟩ := p
    let s : Finset (Fin n × Fin n × Fin n) :=
      {(i,j,k), (i,k,j), (j,i,k), (j,k,i), (k,i,j), (k,j,i)}
    have hs : s.card ≤ 6 := card_le_six
    refine le_trans (card_le_card ?_) hs
    rintro ⟨x,y,z⟩ h
    simp only [orderedTriples, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton, s, Prod.mk.injEq] at hp h ⊢
    grind



/-- A directed, possibly heterogeneous order-three sum. The field at r
retains the observations outside r. Only coincident unordered triples
can contribute to the second moment. -/
theorem triple_sum_second (m : Fin n → MeasurableSpace Ω) (hle : ∀ r, m r ≤ mΩ)
    (Y : Fin n × Fin n × Fin n → Ω → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ p ∈ orderedTriples n, MemLp (Y p) 2 μ)
    (hb : ∀ p ∈ orderedTriples n, (∫ ω, Y p ω ^ 2 ∂μ) ≤ M)
    (hl : ∀ p ∈ orderedTriples n, ∀ r, r ∉ ({p.1,p.2.1,p.2.2} : Finset (Fin n)) →
      Measurable[m r] (Y p))
    (hz : ∀ p ∈ orderedTriples n, ∀ r, r ∈ ({p.1,p.2.1,p.2.2} : Finset (Fin n)) →
      μ[Y p | m r] =ᵐ[μ] fun _ ↦ 0) :
    (∫ ω, (∑ p ∈ orderedTriples n, Y p ω) ^ 2 ∂μ) ≤ 6 * n ^ 3 * M := by
  let s := orderedTriples n
  let sites := fun p : Fin n × Fin n × Fin n ↦ ({p.1,p.2.1,p.2.2} : Finset (Fin n))
  have hi (p) (h : p ∈ s) (q) (hq : q ∈ s) :
      Integrable (fun ω ↦ Y p ω * Y q ω) μ := (hp p h).integrable_mul (hp q hq)
  have row (p) (h : p ∈ s) :
      (∑ q ∈ s, ∫ ω, Y p ω * Y q ω ∂μ) ≤ 6 * M := by
    let t := s.filter (fun q ↦ p.1 ∈ sites q ∧ p.2.1 ∈ sites q ∧ p.2.2 ∈ sites q)
    have ht : t.card ≤ 6 := triple_permutations p h
    rw [← sum_subset (show t ⊆ s from filter_subset _ _) (by
      intro q hq hn
      have he : ∃ r ∈ sites p, r ∉ sites q := by
        by_contra! he
        exact hn (mem_filter.mpr ⟨hq, he _ (by simp [sites]), he _ (by simp [sites]),
          he _ (by simp [sites])⟩)
      obtain ⟨r, hr, hn'⟩ := he
      exact triple_orthogonal (hle r) (hp p h) (hp q hq) (hl q hq r hn') (hz p h r hr))]
    have bound (q) (hq : q ∈ t) : (∫ ω, Y p ω * Y q ω ∂μ) ≤ M := by
      have hq' := (mem_filter.mp hq).1
      have hu := integral_mono (hi p h q hq')
        (((hp p h).integrable_sq.add (hp q hq').integrable_sq).div_const 2)
        (fun ω ↦ show Y p ω * Y q ω ≤ (Y p ω ^ 2 + Y q ω ^ 2) / 2 by
          nlinarith only [sq_nonneg (Y p ω - Y q ω)])
      simp only [Pi.add_apply] at hu
      rw [integral_div, integral_add (hp p h).integrable_sq (hp q hq').integrable_sq] at hu
      linarith only [hu, hb p h, hb q hq']
    refine (sum_le_sum bound).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hM
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun p h ↦ integrable_finsetSum _ (hi p h)]
  refine le_trans (b := ∑ _p ∈ orderedTriples n, 6 * M) (sum_le_sum (fun p h ↦ ?_)) ?_
  · rw [integral_finsetSum _ (hi p h)]
    exact row p h
  rw [sum_const, nsmul_eq_mul, show 6 * (n : ℝ) ^ 3 * M = n ^ 3 * (6 * M) by ring]
  have hc : (orderedTriples n).card ≤ n ^ 3 := by
    simpa [pow_succ, mul_assoc] using card_le_univ (orderedTriples n)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)


/-- Pair projection of a directed order-three sum. The pair is the
conditional expectation when the first site is omitted. Omitting either
other site gives equal conditional means for the triple and the pair. -/
theorem triple_projection_second (m : Fin n → MeasurableSpace Ω) (hle : ∀ r, m r ≤ mΩ)
    (Y : Fin n × Fin n × Fin n → Ω → ℝ) (H : Fin n → Fin n → Ω → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ p ∈ orderedTriples n, MemLp (Y p) 2 μ)
    (hb : ∀ p ∈ orderedTriples n, (∫ ω, Y p ω ^ 2 ∂μ) ≤ M)
    (hl : ∀ p ∈ orderedTriples n, ∀ r, r ∉ ({p.1,p.2.1,p.2.2} : Finset (Fin n)) →
      Measurable[m r] (Y p))
    (hh : ∀ j k, j ≠ k → ∀ r, r ≠ j → r ≠ k → Measurable[m r] (H j k))
    (hproj : ∀ p ∈ orderedTriples n, μ[Y p | m p.1] =ᵐ[μ] H p.2.1 p.2.2)
    (hz : ∀ p ∈ orderedTriples n, ∀ r, r = p.2.1 ∨ r = p.2.2 →
      μ[Y p | m r] =ᵐ[μ] μ[H p.2.1 p.2.2 | m r]) :
    (∫ ω, (∑ p ∈ orderedTriples n, (Y p ω - H p.2.1 p.2.2 ω)) ^ 2 ∂μ) ≤
      6 * n ^ 3 * M := by
  let G := fun p : Fin n × Fin n × Fin n ↦ H p.2.1 p.2.2
  have hG (p) (h : p ∈ orderedTriples n) : MemLp (G p) 2 μ :=
    ((hp p h).condExp one_le_two).ae_eq (hproj p h)
  have hm (p) (h : p ∈ orderedTriples n) : Measurable[m p.1] (G p) := by
    obtain ⟨a,b,c⟩ := (mem_filter.mp h).2
    exact hh _ _ c _ a b
  have hc (p) (h : p ∈ orderedTriples n) (r) (hr : r ∈ ({p.1,p.2.1,p.2.2} : Finset _)) :
      μ[Y p - G p | m r] =ᵐ[μ] fun _ ↦ 0 := by
    have he : μ[Y p | m r] =ᵐ[μ] μ[G p | m r] := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | hr
      · rw [condExp_of_stronglyMeasurable (hle _) (hm p h).stronglyMeasurable
          ((hG p h).integrable one_le_two)]
        exact hproj p h
      exact hz p h r hr
    filter_upwards [condExp_sub ((hp p h).integrable one_le_two)
      ((hG p h).integrable one_le_two) (m r), he] with ω hω hw
    rw [hω, Pi.sub_apply, hw, sub_self]
  refine triple_sum_second m hle (fun p ↦ Y p - G p) hM
    (fun p h ↦ (hp p h).sub (hG p h)) ?_ ?_ hc
  · intro p h
    have hf := (hp p h).sub (hG p h)
    have ho := triple_orthogonal (hle _) hf (hG p h) (hm p h) (hc p h _ (by simp))
    have hi := hf.integrable_mul (hG p h)
    have ht := integral_mono hf.integrable_sq
      ((hp p h).integrable_sq.sub (hi.const_mul 2))
      (fun ω ↦ show (Y p ω - G p ω) ^ 2 ≤ Y p ω ^ 2 - 2 * ((Y p ω - G p ω) * G p ω)
        by nlinarith only [sq_nonneg (G p ω)])
    rw [integral_sub' (hp p h).integrable_sq (hi.const_mul 2), integral_const_mul] at ht
    change (∫ ω, ((Y p - G p) * G p) ω ∂μ) = 0 at ho
    rw [ho, mul_zero, sub_zero] at ht
    exact ht.trans (hb p h)
  · intro p h r hr
    have hu := (mem_filter.mp h).2.2.2
    have hs := hl p h r hr
    simp only [mem_insert, mem_singleton, not_or] at hr
    exact hs.sub (hh _ _ hu r hr.2.1 hr.2.2)

end ELU
