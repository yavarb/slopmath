import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SlopMath.Roots.Numeric

open scoped BigOperators

/-- Closed real interval `[lo, hi]` for certified finite-precision arithmetic. -/
structure Interval where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi

/-- Membership of a real number inside an `Interval`. -/
def Interval.Mem (I : Interval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Exact addition of intervals. -/
def Interval.add (I J : Interval) : Interval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  valid := add_le_add I.valid J.valid

/-- Soundness of interval addition. -/
theorem Interval.add_mem {I J : Interval} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (I.add J).Mem (x + y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Width of an interval. -/
def Interval.width (I : Interval) : ℝ := I.hi - I.lo

theorem Interval.width_nonneg (I : Interval) : 0 ≤ I.width :=
  sub_nonneg.mpr I.valid

theorem Interval.add_width (I J : Interval) :
    (I.add J).width = I.width + J.width := by
  unfold Interval.width Interval.add
  ring

/-- Nonnegative interval multiplication. -/
def Interval.mulNonneg (I J : Interval) (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : Interval where
  lo := I.lo * J.lo
  hi := I.hi * J.hi
  valid := mul_le_mul I.valid J.valid hJ (le_trans hI I.valid)

theorem Interval.mulNonneg_mem {I J : Interval} {x y : ℝ}
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) (hx : I.Mem x) (hy : J.Mem y) :
    (I.mulNonneg J hI hJ).Mem (x * y) := by
  constructor
  · exact mul_le_mul hx.1 hy.1 hJ (le_trans hI hx.1)
  · exact mul_le_mul hx.2 hy.2 (le_trans hJ hy.1) (le_trans hI I.valid)

/-- Triangle inequality for finite sums of perturbed terms. -/
theorem abs_sum_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs (fun i => f i - g i) s

/-- Exact dot-product perturbation envelope: decomposes error into `x`-error, `y`-error,
and their quadratic cross-term. -/
theorem dot_perturbation_bound {ι : Type*} (s : Finset ι)
    (x x' y y' : ι → ℝ) :
    |∑ i ∈ s, x' i * y' i - ∑ i ∈ s, x i * y i| ≤
      ∑ i ∈ s, (|x' i - x i| * |y i| + |x i| * |y' i - y i| + |x' i - x i| * |y' i - y i|) := by
  have hterm : ∀ i,
      |x' i * y' i - x i * y i| ≤
        |x' i - x i| * |y i| + |x i| * |y' i - y i| + |x' i - x i| * |y' i - y i| := by
    intro i
    have hEq : x' i * y' i - x i * y i =
        (x' i - x i) * y i + x i * (y' i - y i) + (x' i - x i) * (y' i - y i) := by ring
    rw [hEq]
    calc
      |(x' i - x i) * y i + x i * (y' i - y i) + (x' i - x i) * (y' i - y i)|
          ≤ |(x' i - x i) * y i + x i * (y' i - y i)| + |(x' i - x i) * (y' i - y i)| :=
        abs_add_le _ _
      _ ≤ |(x' i - x i) * y i| + |x i * (y' i - y i)| + |(x' i - x i) * (y' i - y i)| := by
        linarith [abs_add_le ((x' i - x i) * y i) (x i * (y' i - y i))]
      _ = |x' i - x i| * |y i| + |x i| * |y' i - y i| + |x' i - x i| * |y' i - y i| := by
        rw [abs_mul, abs_mul, abs_mul]
  calc
    |∑ i ∈ s, x' i * y' i - ∑ i ∈ s, x i * y i|
        ≤ ∑ i ∈ s, |x' i * y' i - x i * y i| := abs_sum_sub_le s (fun i => x' i * y' i) (fun i => x i * y i)
    _ ≤ ∑ i ∈ s, (|x' i - x i| * |y i| + |x i| * |y' i - y i| + |x' i - x i| * |y' i - y i|) :=
      Finset.sum_le_sum (fun i _ => hterm i)

/-- Strict discrete decision stability: if `winner` beats every rival by at least `δ` and
every score is perturbed by strictly less than `δ / 2`, the strict argmax cannot flip. -/
theorem argmax_margin_stable {ι : Type*} (s s' : ι → ℝ) (winner : ι) {δ : ℝ}
    (hmargin : ∀ j, j ≠ winner → s winner ≥ s j + δ)
    (hpert : ∀ i, |s' i - s i| < δ / 2) :
    ∀ j, j ≠ winner → s' winner > s' j := by
  intro j hj
  have h1 := (abs_lt.mp (hpert winner)).1
  have h2 := (abs_lt.mp (hpert j)).2
  have hm := hmargin j hj
  linarith

/-- Weak discrete decision stability at the exact `δ / 2` perturbation boundary. -/
theorem argmax_margin_weak {ι : Type*} (s s' : ι → ℝ) (winner : ι) {δ : ℝ}
    (hmargin : ∀ j, j ≠ winner → s winner ≥ s j + δ)
    (hpert : ∀ i, |s' i - s i| ≤ δ / 2) :
    ∀ j, j ≠ winner → s' winner ≥ s' j := by
  intro j hj
  have h1 := (abs_le.mp (hpert winner)).1
  have h2 := (abs_le.mp (hpert j)).2
  have hm := hmargin j hj
  linarith

/-- Perturbation propagation through two composed Lipschitz scalar functions with local errors. -/
theorem lipschitz_compose_error {f f' g g' : ℝ → ℝ} {Lf Lg εf εg x x' : ℝ}
    (hLf : 0 ≤ Lf)
    (hfLip : ∀ a b, |f a - f b| ≤ Lf * |a - b|)
    (hgLip : ∀ a b, |g a - g b| ≤ Lg * |a - b|)
    (hfErr : ∀ a, |f' a - f a| ≤ εf)
    (hgErr : ∀ a, |g' a - g a| ≤ εg) :
    |f' (g' x') - f (g x)| ≤ εf + Lf * εg + Lf * Lg * |x' - x| := by
  have h1 : |f' (g' x') - f (g' x')| ≤ εf := hfErr (g' x')
  have h2 : |f (g' x') - f (g x)| ≤ Lf * |g' x' - g x| := hfLip (g' x') (g x)
  have h3 : |g' x' - g x| ≤ εg + Lg * |x' - x| := by
    calc
      |g' x' - g x| = |(g' x' - g x') + (g x' - g x)| := by ring_nf
      _ ≤ |g' x' - g x'| + |g x' - g x| := abs_add_le _ _
      _ ≤ εg + Lg * |x' - x| := add_le_add (hgErr x') (hgLip x' x)
  have h4 : Lf * |g' x' - g x| ≤ Lf * (εg + Lg * |x' - x|) :=
    mul_le_mul_of_nonneg_left h3 hLf
  calc
    |f' (g' x') - f (g x)| = |(f' (g' x') - f (g' x')) + (f (g' x') - f (g x))| := by ring_nf
    _ ≤ |f' (g' x') - f (g' x')| + |f (g' x') - f (g x)| := abs_add_le _ _
    _ ≤ εf + Lf * (εg + Lg * |x' - x|) := by linarith
    _ = εf + Lf * εg + Lf * Lg * |x' - x| := by ring

end SlopMath.Roots.Numeric
