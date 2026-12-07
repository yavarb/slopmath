import SlopMath.Contrib.PerturbedMarkovStability.Statement
import SlopMath.Contrib.DobrushinGeometricMixing.Proof
import SlopMath.Contrib.PerturbedLyapunovDecay.Proof

namespace SlopMath.Contrib.PerturbedMarkovStability
open SlopMath.Roots.Sampling

theorem main : stmt_main := by
  classical
  intro ι _ _ K L ρ ε hr hlt he kpos kmass lpos lmass diam err p q ppos pmass qpos qmass T
  have law (H : ι → ι → ℝ) (hH : ∀ i j, 0 ≤ H i j) (row : ∀ i, ∑ j, H i j = 1)
      (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hm : ∑ i, u i = 1) (n : ℕ) :
      (∀ i, 0 ≤ ((T H)^[n] u) i) ∧ (∑ i, ((T H)^[n] u) i) = 1 := by
    induction n with
    | zero => exact ⟨hu,hm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (ih.1 i) (hH i j), ?_⟩
      dsimp only [T]
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum, row, mul_one] using ih.2
  have mix (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hm : ∑ i, u i = 1) :
      tvDist Finset.univ (T L u) (T K u) ≤ ε := by
    have col (j) : |T L u j - T K u j| ≤ ∑ i, u i * |L i j - K i j| := by
      dsimp only [T]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      simpa only [abs_mul, abs_of_nonneg (hu _)] using
        Finset.abs_sum_le_sum_abs (fun i => u i * (L i j - K i j)) Finset.univ
    calc
      _ ≤ (1/2 : ℝ) * ∑ j, ∑ i, u i * |L i j - K i j| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => col j) (by norm_num)
      _ = ∑ i, u i * tvDist Finset.univ (L i) (K i) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum]
        unfold tvDist
        ring
      _ ≤ ∑ i, u i * ε := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (err i) (hu i)
      _ = ε := by rw [← Finset.sum_mul, hm, one_mul]
  let d := fun n : ℕ => tvDist Finset.univ ((T L)^[n] p) ((T K)^[n] q)
  have step (n : ℕ) : d (n+1) ≤ ρ*d n + ε := by
    obtain ⟨pu,mu⟩ := law L lpos lmass p ppos pmass n
    obtain ⟨pv,mv⟩ := law K kpos kmass q qpos qmass n
    let u := (T L)^[n] p
    let v := (T K)^[n] q
    have contraction := (SlopMath.Contrib.DobrushinGeometricMixing.main K ρ hr hlt
      kpos kmass diam u v pu pv mu mv).1 1
    change tvDist Finset.univ (T K u) (T K v) ≤ ρ^1 * d n at contraction
    rw [pow_one] at contraction
    dsimp only [d]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (tvDist_triangle _ (T L u) (T K u) (T K v)).trans
      ((add_le_add (mix u pu mu) contraction).trans_eq (add_comm _ _))
  intro n
  simpa [Nat.succ_iterate, d] using
    SlopMath.Contrib.PerturbedLyapunovDecay.main Nat.succ d ρ ε hr hlt he step n 0
end SlopMath.Contrib.PerturbedMarkovStability
