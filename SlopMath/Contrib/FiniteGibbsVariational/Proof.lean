import SlopMath.Contrib.FiniteGibbsVariational.Statement

namespace SlopMath.Contrib.FiniteGibbsVariational

open SlopMath.Roots.InfoOpt SlopMath.Roots.Concentration

theorem main : stmt_main := by
  intro ι D x hp
  let s := D.support
  let u := fun i => Real.log (D.weight i) + x i
  let r := softmax s u
  have hs : s.Nonempty := by
    by_contra! hempty
    have h := D.sum_eq_one
    change (∑ i ∈ s, D.weight i) = 1 at h
    simp [hempty] at h
  have hr (i) : 0 < r i := softmax_pos hs u i
  have hr_sum : ∑ i ∈ s, r i = 1 := softmax_sum_eq_one hs u
  have hZ : logSumExp s u = Real.log (D.expect (fun i => Real.exp (x i))) := by
    unfold logSumExp partitionFn FiniteDist.expect
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [u, Real.exp_add, Real.exp_log (hp i hi)]
  have balance (q : ι → ℝ) (hq : ∑ i ∈ s, q i = 1) :
      (∑ i ∈ s, q i * x i) - klDiv s q D.weight =
        logSumExp s u - klDiv s q r := by
    have oneTerm (i) (hi : i ∈ s) :
        q i * x i - q i * Real.log (q i / D.weight i) =
        q i * logSumExp s u - q i * Real.log (q i / r i) := by
      by_cases hqi : q i = 0
      · simp [hqi]
      have tilt := negLogSoftmax_eq_neg_log hs u i
      change logSumExp s u - (Real.log (D.weight i) + x i) = -Real.log (r i) at tilt
      rw [Real.log_div hqi (hp i hi).ne', Real.log_div hqi (hr i).ne']
      nlinarith only [congrArg (fun z : ℝ => q i * z) tilt]
    have h := Finset.sum_congr rfl oneTerm
    simpa [Finset.sum_sub_distrib, ← Finset.sum_mul, hq, klDiv] using h
  refine ⟨hZ, ?_, fun i _ => hr i, hr_sum, ?_⟩
  · intro q hq hsum
    change (∑ i ∈ s, q i * x i) - klDiv s q D.weight ≤ _
    rw [balance q hsum, ← hZ]
    have per (i) (hi : i ∈ s) : q i - r i ≤ q i * Real.log (q i / r i) := by
      rcases (hq i hi).eq_or_lt with hz | hpos
      · rw [← hz]; linarith [hr i]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hr i) hpos)
      rw [← inv_div, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [inv_div, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at hmul
      linarith only [hmul]
    have h := Finset.sum_le_sum per
    rw [Finset.sum_sub_distrib, hsum, hr_sum, sub_self] at h
    exact sub_le_self _ h
  · change (∑ i ∈ s, r i * x i) - klDiv s r D.weight = _
    rw [balance r hr_sum, ← hZ]
    simp [klDiv, fun i => div_self (hr i).ne']

end SlopMath.Contrib.FiniteGibbsVariational
