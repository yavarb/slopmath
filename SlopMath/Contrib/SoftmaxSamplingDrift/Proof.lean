import SlopMath.Contrib.SoftmaxSamplingDrift.Statement
import SlopMath.Contrib.AsymmetricLogitStability.Proof
import SlopMath.Contrib.PinskerFinite.Proof

namespace SlopMath.Contrib.SoftmaxSamplingDrift
open SlopMath.Roots.InfoOpt SlopMath.Roots.Sampling

theorem main : stmt_main := by
  classical
  intro ι s x y lo hi hs hb
  let p := softmax s y
  let q := softmax s x
  have hp := softmax_sum_eq_one hs y
  have hq := softmax_sum_eq_one hs x
  have logbound (i) (hi' : i ∈ s) : Real.log (p i / q i) ≤ hi-lo := by
    have h := SlopMath.Contrib.AsymmetricLogitStability.main hs hb hi'
    rw [negLogSoftmax_eq_neg_log hs y, negLogSoftmax_eq_neg_log hs x] at h
    rw [Real.log_div (softmax_pos hs y i).ne' (softmax_pos hs x i).ne']
    linarith [(abs_le.mp h).1]
  have kl : klDiv s p q ≤ hi-lo := calc
    _ ≤ ∑ i ∈ s, p i * (hi-lo) := Finset.sum_le_sum fun i hi' =>
      mul_le_mul_of_nonneg_left (logbound i hi') (softmax_pos hs y i).le
    _ = _ := by rw [← Finset.sum_mul, hp, one_mul]
  have pinsker := SlopMath.Contrib.PinskerFinite.main s p q
    (fun i _ => softmax_pos hs y i) (fun i _ => softmax_pos hs x i) hp hq
  have tv : tvDist s p q ≤ Real.sqrt ((hi-lo)/2) := Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨kl, tv, fun E hE => (tvDist_event_bound hE hp hq).trans tv⟩
end SlopMath.Contrib.SoftmaxSamplingDrift
