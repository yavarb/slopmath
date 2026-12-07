import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SlopMath.Roots.Concentration

open scoped BigOperators

/-- Finite-support weighted probability space `(s, w)`. -/
structure FiniteDist (ι : Type*) where
  support : Finset ι
  weight : ι → ℝ
  weight_nonneg : ∀ i ∈ support, 0 ≤ weight i
  sum_eq_one : ∑ i ∈ support, weight i = 1

/-- Expectation of `f` under a finite distribution `D`. -/
def FiniteDist.expect {ι : Type*} (D : FiniteDist ι) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ D.support, D.weight i * f i

/-- Probability of a decidable event `P` under `D`. -/
def FiniteDist.prob {ι : Type*} (D : FiniteDist ι) (P : ι → Prop) [DecidablePred P] : ℝ :=
  ∑ i ∈ D.support.filter P, D.weight i

theorem FiniteDist.prob_nonneg {ι : Type*} (D : FiniteDist ι)
    (P : ι → Prop) [DecidablePred P] : 0 ≤ D.prob P := by
  unfold FiniteDist.prob
  exact Finset.sum_nonneg (fun i hi => D.weight_nonneg i (Finset.mem_of_mem_filter i hi))

theorem FiniteDist.prob_le_one {ι : Type*} (D : FiniteDist ι)
    (P : ι → Prop) [DecidablePred P] : D.prob P ≤ 1 := by
  unfold FiniteDist.prob
  calc
    ∑ i ∈ D.support.filter P, D.weight i ≤ ∑ i ∈ D.support, D.weight i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P D.support)
        (fun i hi _ => D.weight_nonneg i hi)
    _ = 1 := D.sum_eq_one

/-- Exact finite-support Markov inequality. -/
theorem markov_finset {ι : Type*} (D : FiniteDist ι) {f : ι → ℝ} {a : ℝ}
    (hf : ∀ i ∈ D.support, 0 ≤ f i) (ha : 0 < a) :
    D.prob (fun i => a ≤ f i) ≤ D.expect f / a := by
  rw [le_div_iff₀ ha]
  unfold FiniteDist.prob FiniteDist.expect
  rw [Finset.sum_mul]
  calc
    ∑ i ∈ D.support.filter (fun i => a ≤ f i), D.weight i * a
        ≤ ∑ i ∈ D.support.filter (fun i => a ≤ f i), D.weight i * f i := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hmem := Finset.mem_filter.mp hi
      exact mul_le_mul_of_nonneg_left hmem.2 (D.weight_nonneg i hmem.1)
    _ ≤ ∑ i ∈ D.support, D.weight i * f i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro i hi _
      exact mul_nonneg (D.weight_nonneg i hi) (hf i hi)

/-- Exact finite-support Chebyshev inequality. -/
theorem chebyshev_finset {ι : Type*} (D : FiniteDist ι) {f : ι → ℝ} {μ a : ℝ}
    (ha : 0 < a) :
    D.prob (fun i => a ≤ |f i - μ|) ≤ D.expect (fun i => (f i - μ) ^ 2) / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hsub : D.prob (fun i => a ≤ |f i - μ|) ≤ D.prob (fun i => a ^ 2 ≤ (f i - μ) ^ 2) := by
    unfold FiniteDist.prob
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => D.weight_nonneg i (Finset.mem_of_mem_filter i hi))
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    have hsq : a ^ 2 ≤ |f i - μ| ^ 2 := sq_le_sq' (by linarith) hmem.2
    rwa [sq_abs] at hsq
  calc
    D.prob (fun i => a ≤ |f i - μ|)
        ≤ D.prob (fun i => a ^ 2 ≤ (f i - μ) ^ 2) := hsub
    _ ≤ D.expect (fun i => (f i - μ) ^ 2) / a ^ 2 :=
      markov_finset D (fun i _ => sq_nonneg (f i - μ)) ha2

/-- Cramér-Chernoff exponential moment inequality for any `t > 0`. -/
theorem chernoff_finset {ι : Type*} (D : FiniteDist ι) (f : ι → ℝ) {a t : ℝ} (ht : 0 < t) :
    D.prob (fun i => a ≤ f i) ≤ Real.exp (-t * a) * D.expect (fun i => Real.exp (t * f i)) := by
  have hexp_pos : 0 < Real.exp (t * a) := Real.exp_pos (t * a)
  have hsub : D.prob (fun i => a ≤ f i) ≤ D.prob (fun i => Real.exp (t * a) ≤ Real.exp (t * f i)) := by
    unfold FiniteDist.prob
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => D.weight_nonneg i (Finset.mem_of_mem_filter i hi))
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hmem.1, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.2 (le_of_lt ht))⟩
  have hmarkov := markov_finset D (f := fun i => Real.exp (t * f i)) (a := Real.exp (t * a))
    (fun i _ => le_of_lt (Real.exp_pos _)) hexp_pos
  calc
    D.prob (fun i => a ≤ f i)
        ≤ D.prob (fun i => Real.exp (t * a) ≤ Real.exp (t * f i)) := hsub
    _ ≤ D.expect (fun i => Real.exp (t * f i)) / Real.exp (t * a) := hmarkov
    _ = Real.exp (-t * a) * D.expect (fun i => Real.exp (t * f i)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- Explicit sub-Gaussian MGF hypothesis with variance proxy `σSq > 0`. -/
structure SubGaussian (ι : Type*) (D : FiniteDist ι) (f : ι → ℝ) (σSq : ℝ) : Prop where
  sigmaSq_pos : 0 < σSq
  mgf_le : ∀ t : ℝ, 0 < t → D.expect (fun i => Real.exp (t * f i)) ≤ Real.exp (t ^ 2 * σSq / 2)

/-- Optimal explicit sub-Gaussian upper tail bound `P[f ≥ a] ≤ exp(-a² / (2σ²))`. -/
theorem subGaussian_tail_bound {ι : Type*} {D : FiniteDist ι} {f : ι → ℝ} {σSq a : ℝ}
    (hsg : SubGaussian ι D f σSq) (ha : 0 < a) :
    D.prob (fun i => a ≤ f i) ≤ Real.exp (-(a ^ 2) / (2 * σSq)) := by
  have ht : 0 < a / σSq := div_pos ha hsg.sigmaSq_pos
  have hch := chernoff_finset D f (a := a) ht
  have hmgf := hsg.mgf_le (a / σSq) ht
  have hmul : Real.exp (-(a / σSq) * a) * D.expect (fun i => Real.exp (a / σSq * f i)) ≤
      Real.exp (-(a / σSq) * a) * Real.exp ((a / σSq) ^ 2 * σSq / 2) :=
    mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
  have hne : σSq ≠ 0 := ne_of_gt hsg.sigmaSq_pos
  have hexp : -(a / σSq) * a + (a / σSq) ^ 2 * σSq / 2 = -(a ^ 2) / (2 * σSq) := by
    field_simp [hne]
    ring
  calc
    D.prob (fun i => a ≤ f i)
        ≤ Real.exp (-(a / σSq) * a) * D.expect (fun i => Real.exp (a / σSq * f i)) := hch
    _ ≤ Real.exp (-(a / σSq) * a) * Real.exp ((a / σSq) ^ 2 * σSq / 2) := hmul
    _ = Real.exp (-(a / σSq) * a + (a / σSq) ^ 2 * σSq / 2) := (Real.exp_add _ _).symm
    _ = Real.exp (-(a ^ 2) / (2 * σSq)) := by rw [hexp]

/-- Finite union bound over an indexed family of events. -/
theorem union_bound_finset {ι κ : Type*} [DecidableEq ι] (D : FiniteDist ι)
    (events : Finset κ) (E : κ → ι → Prop) [∀ k, DecidablePred (E k)] :
    D.prob (fun i => ∃ k ∈ events, E k i) ≤ ∑ k ∈ events, D.prob (E k) := by
  classical
  induction events using Finset.induction_on with
  | empty =>
    unfold FiniteDist.prob
    simp
  | @insert k₀ rest hk₀ ih =>
    have hsplit : D.prob (fun i => ∃ k ∈ insert k₀ rest, E k i) ≤
        D.prob (E k₀) + D.prob (fun i => ∃ k ∈ rest, E k i) := by
      unfold FiniteDist.prob
      have hsub : D.support.filter (fun i => ∃ k ∈ insert k₀ rest, E k i) ⊆
          D.support.filter (E k₀) ∪ D.support.filter (fun i => ∃ k ∈ rest, E k i) := by
        intro i hi
        have hm := Finset.mem_filter.mp hi
        rcases hm.2 with ⟨k, hk, hEk⟩
        rcases Finset.mem_insert.mp hk with rfl | hkr
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, hEk⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, ⟨k, hkr, hEk⟩⟩)
      calc
        ∑ i ∈ D.support.filter (fun i => ∃ k ∈ insert k₀ rest, E k i), D.weight i
            ≤ ∑ i ∈ D.support.filter (E k₀) ∪ D.support.filter (fun i => ∃ k ∈ rest, E k i), D.weight i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by
            rcases Finset.mem_union.mp hi with h | h
            · exact D.weight_nonneg i (Finset.mem_of_mem_filter i h)
            · exact D.weight_nonneg i (Finset.mem_of_mem_filter i h))
        _ ≤ ∑ i ∈ D.support.filter (E k₀), D.weight i +
            ∑ i ∈ D.support.filter (fun i => ∃ k ∈ rest, E k i), D.weight i := by
          have hui := Finset.sum_union_inter
            (s₁ := D.support.filter (E k₀))
            (s₂ := D.support.filter (fun i => ∃ k ∈ rest, E k i))
            (f := fun i => D.weight i)
          have hinter : 0 ≤ ∑ i ∈ D.support.filter (E k₀) ∩
              D.support.filter (fun i => ∃ k ∈ rest, E k i), D.weight i :=
            Finset.sum_nonneg (fun i hi =>
              D.weight_nonneg i (Finset.mem_of_mem_filter i (Finset.mem_inter.mp hi).1))
          linarith
    rw [Finset.sum_insert hk₀]
    linarith

end SlopMath.Roots.Concentration
