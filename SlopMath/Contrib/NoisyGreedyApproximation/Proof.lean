import SlopMath.Contrib.NoisyGreedyApproximation.Statement
import SlopMath.Contrib.PerturbedLyapunovDecay.Proof

namespace SlopMath.Contrib.NoisyGreedyApproximation
open SlopMath.Roots.CombinatorialOpt

theorem main : stmt_main := by
  classical
  intro α _ f OPT k S ε hk card err empty mono sub start oracle
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let ρ := 1-1/(k : ℝ)
  have hr : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one kp).mpr k1)
  have hlt : ρ < 1 := sub_lt_self _ (one_div_pos.mpr kp)
  let gap := fun t => f OPT - f (S t)
  have step (t : ℕ) (ht : t < k) : gap (t+1) ≤ ρ*gap t + ε := by
    obtain ⟨e, next, approx⟩ := oracle t ht
    obtain ⟨j, hj, best⟩ := Finset.exists_max_image (insert e OPT) (marginalGain f (S t))
      (Finset.insert_nonempty _ _)
    have bound := greedy_one_step_gap mono sub (S t) OPT
      (fun i hi => best i (Finset.mem_insert_of_mem hi))
    have gain : 0 ≤ marginalGain f (S t) j := sub_nonneg.mpr (mono (Finset.subset_insert _ _))
    have near : marginalGain f (S t) j ≤ marginalGain f (S t) e + ε := by
      rcases Finset.mem_insert.mp hj with rfl | h
      · linarith
      · exact approx j h
    have scaled := (bound.trans (mul_le_mul_of_nonneg_right
      (show (OPT.card : ℝ) ≤ k by exact_mod_cast card) gain)).trans
        (mul_le_mul_of_nonneg_left near kp.le)
    have progress := (div_le_iff₀ kp).mpr (by simpa only [mul_comm] using scaled :
      f OPT - f (S t) ≤ (marginalGain f (S t) e + ε) * k)
    dsimp only [gap, ρ]
    rw [next, sub_mul, one_mul, one_div_mul_eq_div]
    unfold marginalGain at progress
    linarith
  let V := fun t => if t ≤ k then max 0 (gap t) else 0
  have nn (t : ℕ) : 0 ≤ V t := by dsimp [V]; split <;> simp
  have law (t : ℕ) : V (t+1) ≤ ρ * V t + ε := by
    have nonneg := add_nonneg (mul_nonneg hr (nn t)) err
    by_cases ht : t < k
    · have g : gap t ≤ V t := by simp [V, ht.le]
      change (if t+1 ≤ k then max 0 (gap (t+1)) else 0) ≤ _
      rw [if_pos (show t+1 ≤ k by omega)]
      exact max_le nonneg ((step t ht).trans (add_le_add (mul_le_mul_of_nonneg_left g hr) le_rfl))
    · simpa [V, show ¬ t+1 ≤ k by omega] using nonneg
  have h := SlopMath.Contrib.PerturbedLyapunovDecay.main Nat.succ V ρ ε hr hlt err law k 0
  have cost : ε/(1-ρ) = (k : ℝ)*ε := by dsimp [ρ]; field_simp; ring
  rw [cost] at h
  have opt : 0 ≤ f OPT := empty.trans (mono (Finset.empty_subset _))
  have init : V 0 ≤ f OPT := by simp [V, gap, start, opt, empty]
  have powb := Real.one_sub_div_pow_le_exp_neg (n := k) (t := 1) k1
  have geom := (mul_le_mul_of_nonneg_left init (pow_nonneg hr k)).trans
    (mul_le_mul_of_nonneg_right powb opt)
  have final : gap k ≤ V k := by simp [V]
  simp only [Nat.succ_iterate, Nat.zero_add] at h
  change f OPT - f (S k) ≤ V k at final
  linarith
end SlopMath.Contrib.NoisyGreedyApproximation
