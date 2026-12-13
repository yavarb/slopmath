import SlopMath.Contrib.DiscountedGreedyBound.Statement
import SlopMath.Contrib.NoisyGreedyApproximation.Proof

namespace SlopMath.Contrib.DiscountedGreedyBound
open SlopMath.Roots.CombinatorialOpt

/-- Unroll the signed gap directly. An early error is discounted once
for each later step, even if the comparator is overtaken in between. -/
theorem main : stmt_main := by
  intro α _ f OPT k N S ε hk hcard mono sub err oracle
  let ρ := 1 - 1 / (k : ℝ)
  let gap := fun t => f OPT - f (S t)
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one kp).mpr k1)
  have step (t : ℕ) (ht : t < N) : gap (t + 1) ≤ ρ * gap t + ε t := by
    obtain ⟨e, hnext, havg⟩ := oracle t ht
    have gain : 0 ≤ marginalGain f (S t) e :=
      sub_nonneg.mpr (mono (Finset.subset_insert _ _))
    have rem : ((OPT \ S t).card : ℝ) ≤ k := by
      have remNat : (OPT \ S t).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hcard
      exact_mod_cast remNat
    have cover : f OPT - f (S t) ≤ ∑ j ∈ OPT \ S t, marginalGain f (S t) j :=
      (sub_le_sub (mono Finset.subset_union_right) le_rfl).trans
        (submodular_union_gap_le_sum sub (S t) OPT)
    have scaled := (cover.trans havg).trans (mul_le_mul_of_nonneg_right rem
      (add_nonneg gain (err t ht)))
    have progress : (f OPT - f (S t)) / k ≤ marginalGain f (S t) e + ε t :=
      (div_le_iff₀ kp).mpr (by rw [mul_comm]; exact scaled)
    dsimp only [gap, ρ]
    rw [hnext, sub_mul, one_mul, one_div_mul_eq_div]
    unfold marginalGain at progress
    linarith only [progress]
  have unroll (n : ℕ) (hn : n ≤ N) :
      gap n ≤ ρ ^ n * gap 0 + ∑ t ∈ Finset.range n, ρ ^ (n - (t + 1)) * ε t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have shift :
          ρ * (∑ t ∈ Finset.range n, ρ ^ (n - (t + 1)) * ε t) =
            ∑ t ∈ Finset.range n, ρ ^ (n + 1 - (t + 1)) * ε t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htn := Finset.mem_range.mp ht
        rw [show n + 1 - (t + 1) = n - (t + 1) + 1 by omega, pow_succ]
        ring
      refine (step n hn).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left
        (ih (Nat.le_of_succ_le hn)) hr) le_rfl).trans ?_
      rw [mul_add, shift, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, pow_succ]
      exact le_of_eq (by ring)
  exact unroll N le_rfl

/-- Recover the uniform k-step estimate of NoisyGreedyApproximation. -/
theorem subsumes_uniform : stmt_main → SlopMath.Contrib.NoisyGreedyApproximation.stmt_main := by
  intro bound α _ f OPT k S ε hk card err empty mono sub start oracle
  have h := bound f OPT k k S (fun _ => ε) hk card mono sub (fun _ _ => err) (by
    intro t ht
    obtain ⟨e, hnext, hnear⟩ := oracle t ht
    refine ⟨e, hnext, ?_⟩
    calc
      _ ≤ ∑ _j ∈ OPT \ S t, (marginalGain f (S t) e + ε) :=
        Finset.sum_le_sum (fun j hj => hnear j (Finset.mem_sdiff.mp hj).1)
      _ = _ := by simp [mul_add])
  let ρ := 1 - 1 / (k : ℝ)
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one kp).mpr k1)
  have hu : ρ ≤ 1 := sub_le_self _ (by positivity)
  have budget : (∑ t ∈ Finset.range k, ρ ^ (k - (t + 1)) * ε) ≤ (k : ℝ) * ε := by
    calc
      _ ≤ ∑ _t ∈ Finset.range k, ε := Finset.sum_le_sum (fun _ _ =>
        mul_le_of_le_one_left err (pow_le_one₀ hr hu))
      _ = _ := by simp
  have opt : 0 ≤ f OPT := empty.trans (mono (Finset.empty_subset _))
  have init : f OPT - f (S 0) ≤ f OPT := sub_le_self _ (by rwa [start])
  have geom := (mul_le_mul_of_nonneg_left init (pow_nonneg hr k)).trans
    (mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg (n := k) (t := 1) k1) opt)
  have result := h.trans (add_le_add geom budget)
  linarith only [result]

end SlopMath.Contrib.DiscountedGreedyBound
