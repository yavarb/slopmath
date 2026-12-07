import SlopMath.Targets.T002_NemhauserWolseyGreedy

namespace SlopMath.Contrib.NemhauserWolseyGreedy

open SlopMath.Roots.CombinatorialOpt

theorem greedy_approximation : SlopMath.Targets.T002_NemhauserWolseyGreedy.target := by
  intro α _ f OPT k S hk hcard hempty hmono hsub hstart hgreedy
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk_one : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hfactor : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_one)
  have hstep (t : ℕ) (ht : t < k) :
      f OPT - f (S (t + 1)) ≤ (1 - 1 / (k : ℝ)) * (f OPT - f (S t)) := by
    obtain ⟨e, hnext, hbest⟩ := hgreedy t ht
    have hgain : 0 ≤ marginalGain f (S t) e :=
      sub_nonneg.mpr (hmono (Finset.subset_insert e (S t)))
    have hgap := (greedy_one_step_gap hmono hsub (S t) OPT hbest).trans
      (mul_le_mul_of_nonneg_right (show (OPT.card : ℝ) ≤ k by exact_mod_cast hcard) hgain)
    have hprogress : (f OPT - f (S t)) / k ≤ marginalGain f (S t) e :=
      (div_le_iff₀ hk_pos).mpr (by simpa only [mul_comm] using hgap)
    rw [hnext, sub_mul, one_mul, one_div_mul_eq_div]
    unfold marginalGain at hprogress
    linarith
  have hdecay (t : ℕ) (ht : t ≤ k) :
      f OPT - f (S t) ≤ (1 - 1 / (k : ℝ)) ^ t * f OPT := by
    induction t with
    | zero => simpa [hstart] using (sub_le_self (f OPT) hempty)
    | succ t ih =>
      calc
        _ ≤ (1 - 1 / (k : ℝ)) * (f OPT - f (S t)) := hstep t ht
        _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * f OPT) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hfactor
        _ = _ := by rw [pow_succ']; ring
  have hopt : 0 ≤ f OPT := hempty.trans (hmono (Finset.empty_subset OPT))
  have hexp := Real.one_sub_div_pow_le_exp_neg (n := k) (t := 1) hk_one
  have hfinal := (hdecay k le_rfl).trans (mul_le_mul_of_nonneg_right hexp hopt)
  linarith

end SlopMath.Contrib.NemhauserWolseyGreedy
