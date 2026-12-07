import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SlopMath.Roots.InfoOpt

open scoped BigOperators

/-- Partition function `Z(x) = ∑_{i ∈ s} exp(x i)`. -/
noncomputable def partitionFn {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Real.exp (x i)

/-- Log-sum-exp `log(∑_{i ∈ s} exp(x i))`. -/
noncomputable def logSumExp {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  Real.log (partitionFn s x)

/-- Finite softmax probability `exp(x i) / ∑_{j ∈ s} exp(x j)`. -/
noncomputable def softmax {ι : Type*} (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (x i) / partitionFn s x

/-- Negative log-softmax loss `-log(softmax s x i)`. -/
noncomputable def negLogSoftmax {ι : Type*} (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  logSumExp s x - x i

/-- Finite Kullback-Leibler divergence `∑_{i ∈ s} p i * log(p i / q i)`. -/
noncomputable def klDiv {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

theorem partitionFn_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    0 < partitionFn s x := by
  unfold partitionFn
  exact Finset.sum_pos (fun i _ => Real.exp_pos (x i)) hs

theorem softmax_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (i : ι) :
    0 < softmax s x i :=
  div_pos (Real.exp_pos (x i)) (partitionFn_pos hs x)

theorem softmax_sum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    ∑ i ∈ s, softmax s x i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partitionFn_pos hs x))

theorem partitionFn_shift {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ℝ) :
    partitionFn s (fun i => x i + c) = Real.exp c * partitionFn s x := by
  unfold partitionFn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Real.exp_add, mul_comm]

/-- Shift invariance of `logSumExp`: adding constant `c` to every logit shifts LSE by `c`. -/
theorem logSumExp_shift {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (c : ℝ) :
    logSumExp s (fun i => x i + c) = logSumExp s x + c := by
  unfold logSumExp
  rw [partitionFn_shift, Real.log_mul (ne_of_gt (Real.exp_pos c)) (ne_of_gt (partitionFn_pos hs x)),
    Real.log_exp, add_comm]

/-- Gauge invariance of softmax under uniform logit shifts. -/
theorem softmax_shift_invariant {ι : Type*} {s : Finset ι} (x : ι → ℝ) (c : ℝ) (i : ι) :
    softmax s (fun j => x j + c) i = softmax s x i := by
  unfold softmax
  rw [Real.exp_add, partitionFn_shift, mul_comm (Real.exp (x i)) (Real.exp c)]
  exact mul_div_mul_left (Real.exp (x i)) (partitionFn s x) (ne_of_gt (Real.exp_pos c))

theorem negLogSoftmax_eq_neg_log {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) (i : ι) :
    negLogSoftmax s x i = -Real.log (softmax s x i) := by
  unfold negLogSoftmax logSumExp softmax
  rw [Real.log_div (ne_of_gt (Real.exp_pos (x i))) (ne_of_gt (partitionFn_pos hs x)),
    Real.log_exp]
  ring

/-- Pointwise monotonicity of `logSumExp`. -/
theorem logSumExp_mono {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ}
    (hxy : ∀ i ∈ s, x i ≤ y i) :
    logSumExp s x ≤ logSumExp s y := by
  unfold logSumExp
  apply Real.log_le_log (partitionFn_pos hs x)
  unfold partitionFn
  exact Finset.sum_le_sum (fun i hi => Real.exp_le_exp.mpr (hxy i hi))

/-- `ℓ_∞` 1-Lipschitz stability of `logSumExp`. -/
theorem logSumExp_lipschitz_inf {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x y : ι → ℝ} {ε : ℝ} (hε : ∀ i ∈ s, |x i - y i| ≤ ε) :
    |logSumExp s x - logSumExp s y| ≤ ε := by
  have h1 : logSumExp s x ≤ logSumExp s y + ε := by
    calc
      logSumExp s x ≤ logSumExp s (fun i => y i + ε) :=
        logSumExp_mono hs (fun i hi => by linarith [(abs_le.mp (hε i hi)).2])
      _ = logSumExp s y + ε := logSumExp_shift hs y ε
  have h2 : logSumExp s y ≤ logSumExp s x + ε := by
    calc
      logSumExp s y ≤ logSumExp s (fun i => x i + ε) :=
        logSumExp_mono hs (fun i hi => by linarith [(abs_le.mp (hε i hi)).1])
      _ = logSumExp s x + ε := logSumExp_shift hs x ε
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `2ε` negative log-softmax perturbation bound under `ℓ_∞` logit error `ε`. -/
theorem negLogSoftmax_perturbation {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x y : ι → ℝ} {ε : ℝ} (hε : ∀ j ∈ s, |x j - y j| ≤ ε) {i : ι} (hi : i ∈ s) :
    |negLogSoftmax s x i - negLogSoftmax s y i| ≤ 2 * ε := by
  unfold negLogSoftmax
  have hlse := logSumExp_lipschitz_inf hs hε
  have hi' := hε i hi
  have hEq : (logSumExp s x - x i) - (logSumExp s y - y i) =
      (logSumExp s x - logSumExp s y) - (x i - y i) := by ring
  rw [hEq]
  calc
    |(logSumExp s x - logSumExp s y) - (x i - y i)|
        ≤ |logSumExp s x - logSumExp s y| + |x i - y i| := abs_sub _ _
    _ ≤ ε + ε := add_le_add hlse hi'
    _ = 2 * ε := by ring

/-- Lower bound: every coordinate is bounded above by `logSumExp`. -/
theorem le_logSumExp {ι : Type*} {s : Finset ι} (x : ι → ℝ) {i : ι} (hi : i ∈ s) :
    x i ≤ logSumExp s x := by
  unfold logSumExp partitionFn
  have hle : Real.exp (x i) ≤ ∑ j ∈ s, Real.exp (x j) :=
    Finset.single_le_sum (f := fun j => Real.exp (x j)) (fun j _ => le_of_lt (Real.exp_pos (x j))) hi
  have hlog := Real.log_le_log (Real.exp_pos (x i)) hle
  rwa [Real.log_exp] at hlog

/-- Gibbs' inequality: finite KL divergence between positive probability distributions is nonnegative. -/
theorem klDiv_nonneg {ι : Type*} {s : Finset ι} {p q : ι → ℝ}
    (hp_pos : ∀ i ∈ s, 0 < p i)
    (hq_pos : ∀ i ∈ s, 0 < q i)
    (hp_sum : ∑ i ∈ s, p i = 1)
    (hq_sum : ∑ i ∈ s, q i = 1) :
    0 ≤ klDiv s p q := by
  unfold klDiv
  have hterm : ∀ i ∈ s, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i hi
    have hpi := hp_pos i hi
    have hqi := hq_pos i hi
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hqi hpi)
    have hinv : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul : p i * (1 - q i / p i) ≤ p i * Real.log (p i / q i) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpi)
    have hsimp : p i * (1 - q i / p i) = p i - q i := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hpi)]
    linarith
  have hsum : ∑ i ∈ s, (p i - q i) ≤ ∑ i ∈ s, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self] at hsum
  exact hsum

end SlopMath.Roots.InfoOpt
