import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SlopMath.Roots.Sampling

open scoped BigOperators

/-- Total variation distance `½ ∑_{i ∈ s} |p i - q i|` on a finite support `s`. -/
noncomputable def tvDist {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i|

theorem tvDist_nonneg {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    0 ≤ tvDist s p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => abs_nonneg _))

theorem tvDist_symm {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    tvDist s p q = tvDist s q p := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl (fun i _ => abs_sub_comm (p i) (q i))

theorem tvDist_triangle {ι : Type*} (s : Finset ι) (p q r : ι → ℝ) :
    tvDist s p r ≤ tvDist s p q + tvDist s q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum (fun i _ => abs_sub_le (p i) (q i) (r i))

/-- Event probability difference is bounded by total variation distance for normalized
probability distributions. -/
theorem tvDist_event_bound {ι : Type*} [DecidableEq ι] {s E : Finset ι} (hEs : E ⊆ s)
    {p q : ι → ℝ} (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1) :
    |∑ i ∈ E, p i - ∑ i ∈ E, q i| ≤ tvDist s p q := by
  have hcomp : ∑ i ∈ s \ E, (p i - q i) = -(∑ i ∈ E, (p i - q i)) := by
    have hsplit := Finset.sum_sdiff hEs (f := fun i => p i - q i)
    have hzero : ∑ i ∈ s, (p i - q i) = 0 := by
      rw [Finset.sum_sub_distrib, hp, hq, sub_self]
    linarith
  have h1 : |∑ i ∈ E, (p i - q i)| ≤ ∑ i ∈ E, |p i - q i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ i ∈ E, (p i - q i)| ≤ ∑ i ∈ s \ E, |p i - q i| := by
    calc
      |∑ i ∈ E, (p i - q i)| = |-(∑ i ∈ E, (p i - q i))| := (abs_neg _).symm
      _ = |∑ i ∈ s \ E, (p i - q i)| := by rw [← hcomp]
      _ ≤ ∑ i ∈ s \ E, |p i - q i| := Finset.abs_sum_le_sum_abs _ _
  have hsum : ∑ i ∈ s \ E, |p i - q i| + ∑ i ∈ E, |p i - q i| = ∑ i ∈ s, |p i - q i| :=
    Finset.sum_sdiff hEs
  rw [← Finset.sum_sub_distrib]
  unfold tvDist
  linarith

/-- Exact truncated geometric expected trial count `∑_{k=0}^{n-1} (1 - p)^k = (1 - (1 - p)^n) / p`. -/
theorem geometric_expected_trials_truncated {p : ℝ} (hp : p ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 - p) ^ k = (1 - (1 - p) ^ n) / p := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [hp]
    ring

/-- Upper bound `≤ 1 / p` on truncated expected rejection-sampling trials whenever `0 < p ≤ 1`. -/
theorem geometric_expected_trials_le_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 - p) ^ k ≤ 1 / p := by
  rw [geometric_expected_trials_truncated (ne_of_gt hp0) n]
  have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hp0)

/-- Exact one-trial rejection-sampling acceptance probability under an upper envelope `M * q ≥ t`. -/
theorem rejection_acceptance_prob {ι : Type*} (s : Finset ι) (q t : ι → ℝ) {M : ℝ}
    (hM : 0 < M)
    (hq_pos : ∀ i ∈ s, 0 < q i)
    (ht_nonneg : ∀ i ∈ s, 0 ≤ t i)
    (henv : ∀ i ∈ s, t i ≤ M * q i) :
    (∑ i ∈ s, q i * (t i / (M * q i))) = (∑ i ∈ s, t i) / M ∧
      ∀ i ∈ s, 0 ≤ t i / (M * q i) ∧ t i / (M * q i) ≤ 1 := by
  constructor
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hqi := ne_of_gt (hq_pos i hi)
    have hM' := ne_of_gt hM
    field_simp [hqi, hM']
  · intro i hi
    have hden : 0 < M * q i := mul_pos hM (hq_pos i hi)
    exact ⟨div_nonneg (ht_nonneg i hi) (le_of_lt hden), (div_le_one hden).mpr (henv i hi)⟩

end SlopMath.Roots.Sampling
