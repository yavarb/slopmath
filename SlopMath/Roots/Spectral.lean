import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SlopMath.Roots.Spectral

open scoped BigOperators

/-- Discrete-time Lyapunov geometric decay certificate: if `V (f x) ≤ ρ * V x` along
every state transition with `0 ≤ ρ`, then `V (f^[n] x) ≤ ρ^n * V x`. -/
theorem lyapunov_geometric_decay {α : Type*} (f : α → α) (V : α → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hstep : ∀ x, V (f x) ≤ ρ * V x) :
    ∀ n : ℕ, ∀ x : α, V (f^[n] x) ≤ ρ ^ n * V x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', pow_succ']
    calc
      V (f (f^[n] x)) ≤ ρ * V (f^[n] x) := hstep (f^[n] x)
      _ ≤ ρ * (ρ ^ n * V x) := mul_le_mul_of_nonneg_left (ih x) hρ
      _ = ρ * ρ ^ n * V x := by ring

/-- Metric contraction iterate bound around a fixed point `xStar`. -/
theorem contraction_iterate_bound {α : Type*} (f : α → α) (dist : α → α → ℝ)
    (xStar : α) {ρ : ℝ} (hρ : 0 ≤ ρ) (hfix : f xStar = xStar)
    (hcontract : ∀ x y, dist (f x) (f y) ≤ ρ * dist x y) :
    ∀ n : ℕ, ∀ x : α, dist (f^[n] x) xStar ≤ ρ ^ n * dist x xStar := by
  have hstep : ∀ x, dist (f x) xStar ≤ ρ * dist x xStar := by
    intro x
    calc
      dist (f x) xStar = dist (f x) (f xStar) := by rw [hfix]
      _ ≤ ρ * dist x xStar := hcontract x xStar
  exact lyapunov_geometric_decay f (fun x => dist x xStar) hρ hstep

/-- Exact energy conservation for planar 2D orthogonal rotations (`c² + s² = 1`). -/
theorem givens_rotation_energy {c s x y : ℝ} (hunit : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
        = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = 1 * (x ^ 2 + y ^ 2) := by rw [hunit]
    _ = x ^ 2 + y ^ 2 := one_mul _

/-- Strict diagonal dominance (Gershgorin / Lévy-Desplanques full-rank certificate):
any strictly diagonally dominant finite real matrix has trivial kernel. -/
theorem diag_dominant_kernel_trivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|)
    {v : ι → ℝ} (hv : Matrix.mulVec A v = 0) :
    v = 0 := by
  by_contra hne
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hnonempty : (Finset.univ : Finset ι).Nonempty := by
    rcases hex with ⟨i, _⟩
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hnonempty
  have hvk_pos : 0 < |v k| := by
    rcases hex with ⟨i, hi⟩
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hkmax i (Finset.mem_univ i))
  have hrow : ∑ j : ι, A k j * v j = 0 := congrFun hv k
  have hsplit : A k k * v k + ∑ j ∈ Finset.univ.erase k, A k j * v j = 0 := by
    simpa [Finset.add_sum_erase _ _ (Finset.mem_univ k)] using hrow
  have hdiag : |A k k| * |v k| = |∑ j ∈ Finset.univ.erase k, A k j * v j| := by
    have heq : A k k * v k = -(∑ j ∈ Finset.univ.erase k, A k j * v j) := by linarith
    rw [← abs_mul, heq, abs_neg]
  have hoff : |∑ j ∈ Finset.univ.erase k, A k j * v j| ≤
      (∑ j ∈ Finset.univ.erase k, |A k j|) * |v k| := by
    calc
      |∑ j ∈ Finset.univ.erase k, A k j * v j|
          ≤ ∑ j ∈ Finset.univ.erase k, |A k j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase k, |A k j| * |v j| := by
        refine Finset.sum_congr rfl (fun j _ => abs_mul (A k j) (v j))
      _ ≤ ∑ j ∈ Finset.univ.erase k, |A k j| * |v k| := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact mul_le_mul_of_nonneg_left (hkmax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase k, |A k j|) * |v k| := (Finset.sum_mul _ _ _).symm
  have hlt : (∑ j ∈ Finset.univ.erase k, |A k j|) * |v k| < |A k k| * |v k| :=
    mul_lt_mul_of_pos_right (hdom k) hvk_pos
  linarith

end SlopMath.Roots.Spectral
