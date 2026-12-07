import SlopMath.Contrib.FiniteEntropyTransport.Statement
import SlopMath.Contrib.FiniteGibbsVariational.Proof
import SlopMath.Contrib.HoeffdingFinite.Proof

namespace SlopMath.Contrib.FiniteEntropyTransport
open SlopMath.Roots.InfoOpt SlopMath.Roots.Concentration

theorem main : stmt_main := by
  intro ι D q f a b hp hq mass hab hb
  let m := D.expect f
  let g := fun i => f i - m
  let d := (∑ i ∈ D.support, q i * f i) - m
  let v := (b-a)^2 / 4
  have hv : 0 < v := by dsimp [v]; positivity
  have centered : D.expect g = 0 := by
    simp [FiniteDist.expect, g, m, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D.sum_eq_one]
  have plus := SlopMath.Contrib.HoeffdingFinite.main D g (a-m) (b-m) (by linarith)
    centered (fun i hi => ⟨sub_le_sub_right (hb i hi).1 _, sub_le_sub_right (hb i hi).2 _⟩)
  have minus := SlopMath.Contrib.HoeffdingFinite.main D (fun i => -g i) (m-b) (m-a)
    (by linarith) (by simpa [FiniteDist.expect, Finset.sum_neg_distrib] using congrArg Neg.neg centered)
    (fun i hi => by dsimp [g]; obtain ⟨l,r⟩ := hb i hi; constructor <;> linarith)
  rw [show b-m-(a-m) = b-a by ring] at plus
  rw [show m-a-(m-b) = b-a by ring] at minus
  have mgf (t : ℝ) : D.expect (fun i => Real.exp (t * g i)) ≤ Real.exp (t^2 * v / 2) := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simpa [v] using minus.mgf_le (-t) (neg_pos.mpr ht)
    · simp [FiniteDist.expect, D.sum_eq_one]
    · exact plus.mgf_le t ht
  have bound (t : ℝ) : t*d - klDiv D.support q D.weight ≤ t^2*v/2 := by
    let z := fun i => t * g i
    have h := (SlopMath.Contrib.FiniteGibbsVariational.main D z hp).2.1 q hq mass
    have hz : 0 < D.expect (fun i => Real.exp (z i)) := by
      have hs : D.support.Nonempty := by
        by_contra! he
        have hm := D.sum_eq_one
        simp [he] at hm
      exact Finset.sum_pos (fun i hi => mul_pos (hp i hi) (Real.exp_pos _)) hs
    have logb := Real.log_le_log hz (mgf t)
    rw [Real.log_exp] at logb
    have avg : (∑ i ∈ D.support, q i * z i) = t*d := by
      simp only [z, g, mul_left_comm (q _) t, ← Finset.mul_sum, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul, d]
    change (∑ i ∈ D.support, q i * z i) - _ ≤ _ at h
    rw [avg] at h
    exact h.trans logb
  have h := bound (d/v)
  field_simp [hv.ne'] at h
  change d^2 ≤ _
  have factor : (b-a)^2/2 = 2*v := by dsimp [v]; ring
  rw [factor]
  nlinarith only [h]
end SlopMath.Contrib.FiniteEntropyTransport
