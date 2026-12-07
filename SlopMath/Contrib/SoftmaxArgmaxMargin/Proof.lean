import Mathlib.Tactic.Linarith
import SlopMath.Contrib.SoftmaxArgmaxMargin.Statement

namespace SlopMath.Contrib.SoftmaxArgmaxMargin

open SlopMath.Roots.InfoOpt SlopMath.Roots.Numeric

theorem certified_softmax_argmax_and_nll : stmt_certified_softmax_argmax_and_nll := by
  intro ι s x x' winner δ ε hs hwin hgap hmargin hpert
  have hstrict : ∀ i, |x' i - x i| < δ / 2 := fun i => lt_of_le_of_lt (hpert i) (by linarith)
  refine ⟨argmax_margin_stable x x' winner hmargin hstrict, ?_⟩
  exact negLogSoftmax_perturbation hs (fun j _ => hpert j) hwin

theorem softmax_ratio_envelope : stmt_softmax_ratio_envelope := by
  intro ι s x x' i ε hs hi hpert
  have hnll := negLogSoftmax_perturbation hs hpert hi
  rw [negLogSoftmax_eq_neg_log hs x' i, negLogSoftmax_eq_neg_log hs x i] at hnll
  have hlog_bounds := abs_le.mp hnll
  have hp : 0 < softmax s x i := softmax_pos hs x i
  have hp' : 0 < softmax s x' i := softmax_pos hs x' i
  constructor
  · have h1 : Real.log (softmax s x i) - 2 * ε ≤ Real.log (softmax s x' i) := by linarith
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hp'] at hexp
    rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv]
    exact hexp
  · have h2 : Real.log (softmax s x' i) ≤ Real.log (softmax s x i) + 2 * ε := by linarith
    have hexp := Real.exp_le_exp.mpr h2
    rw [Real.exp_add, Real.exp_log hp, Real.exp_log hp', mul_comm] at hexp
    exact hexp

end SlopMath.Contrib.SoftmaxArgmaxMargin
