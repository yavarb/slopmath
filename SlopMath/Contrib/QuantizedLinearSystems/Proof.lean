import SlopMath.Contrib.QuantizedLinearSystems.Statement
import SlopMath.Contrib.RobustDiagonalDominance.Proof
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace SlopMath.Contrib.QuantizedLinearSystems
open SlopMath.Roots.Numeric

theorem main : stmt_main := by
  intro ι _ _ _ A E ε error budget
  have ker := (SlopMath.Contrib.RobustDiagonalDominance.main A E ε error budget).2
  let L := (A+E).mulVecLin
  have inj : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    apply ker
    change L (x-y) = 0
    rw [map_sub, h, sub_self]
  refine ⟨?_, ?_⟩
  · intro b
    obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp inj) b
    exact ⟨w, hw, fun z hz => inj (hz.trans hw.symm)⟩
  intro v w η hw i
  have ee : 0 ≤ ε i := (abs_nonneg _).trans (error i i)
  have part := dot_perturbation_bound Finset.univ (A i) ((A+E) i) v w
  simp only [Matrix.add_apply, add_sub_cancel_left] at part
  apply part.trans
  calc
    _ ≤ ∑ j, (ε i * |v j| + |A i j| * η + ε i*η) := by
      apply Finset.sum_le_sum
      intro j _
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (error i j) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)))
        (mul_le_mul (error i j) (hw j) (abs_nonneg _) ee)
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, nsmul_eq_mul]; ring
end SlopMath.Contrib.QuantizedLinearSystems
