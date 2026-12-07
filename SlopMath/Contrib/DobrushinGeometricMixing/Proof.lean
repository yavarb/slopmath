import SlopMath.Contrib.DobrushinGeometricMixing.Statement

namespace SlopMath.Contrib.DobrushinGeometricMixing

open SlopMath.Roots.Sampling SlopMath.Roots.Spectral Filter

private theorem row_contraction {ι : Type} [Fintype ι] [Nonempty ι]
    (K : ι → ι → ℝ) (u v : ι → ℝ) (ρ : ℝ)
    (rows : ∀ i j, tvDist Finset.univ (K i) (K j) ≤ ρ)
    (mass : (∑ i, u i) = ∑ i, v i) :
    let T := fun (p : ι → ℝ) j => ∑ i, p i * K i j
    tvDist Finset.univ (T u) (T v) ≤ ρ * tvDist Finset.univ u v := by
  classical
  let Δ := fun i => u i - v i
  let w := fun j => ∑ i, Δ i * K i j
  let sign := fun j => if 0 ≤ w j then (1 : ℝ) else -1
  let a := fun i => ∑ j, K i j * sign j
  have hsign (j) : |sign j| = 1 := by simp [sign]; split <;> norm_num
  have spread (i l : ι) : |a i - a l| ≤ 2 * ρ := by
    have h := Finset.abs_sum_le_sum_abs (fun j => (K i j - K l j) * sign j) Finset.univ
    simp only [abs_mul, hsign, mul_one] at h
    have rows' := rows i l
    unfold tvDist at rows'
    dsimp [a]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    linarith only [h, rows']
  obtain ⟨l, _, hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let c := a l + ρ
  have centered (i) : |a i - c| ≤ ρ := by
    dsimp [c]
    exact abs_le.mpr ⟨by linarith [hmin i (Finset.mem_univ i)], by linarith [(abs_le.mp (spread i l)).2]⟩
  have zero : ∑ i, Δ i = 0 := by simp [Δ, Finset.sum_sub_distrib, mass]
  have hw (j) : |w j| = w j * sign j := by
    dsimp only [sign]
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (lt_of_not_ge ‹_›)]
  have dual : (∑ j, |w j|) = ∑ i, Δ i * (a i - c) := by
    calc
      _ = ∑ j, ∑ i, Δ i * (K i j * sign j) := by
        simp only [hw, w, Finset.sum_mul, mul_assoc]
      _ = ∑ i, Δ i * a i := by rw [Finset.sum_comm]; simp [a, Finset.mul_sum]
      _ = _ := by simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, zero]
  have bound : (∑ j, |w j|) ≤ (∑ i, |Δ i|) * ρ := by
    rw [dual, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ |Δ i * (a i - c)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (centered i) (abs_nonneg _)
  have diff (j) : (∑ i, u i * K i j) - (∑ i, v i * K i j) = w j := by
    simp [w, Δ, sub_mul, Finset.sum_sub_distrib]
  change (1/2 : ℝ) * (∑ j, |(∑ i, u i * K i j) - ∑ i, v i * K i j|) ≤ ρ * ((1/2) * ∑ i, |Δ i|)
  simp only [diff]
  linarith only [bound]

theorem main : stmt_main := by
  intro ι _ _ K ρ hρ hlt _ hrow hdiam p q _ _ hp hq
  let T := fun (u : ι → ℝ) j => ∑ i, u i * K i j
  let d := fun n : ℕ => tvDist Finset.univ (T^[n] p) (T^[n] q)
  have mass (u : ι → ℝ) (n : ℕ) : (∑ j, (T^[n] u) j) = ∑ i, u i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [T]
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum, hrow, mul_one] using ih
  have step (n : ℕ) : d (n+1) ≤ ρ * d n := by
    dsimp only [d]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply row_contraction K _ _ ρ hdiam
    rw [mass, mass, hp, hq]
  have geometric (n : ℕ) : d n ≤ ρ^n * tvDist Finset.univ p q := by
    simpa [Nat.succ_iterate, d] using lyapunov_geometric_decay Nat.succ d hρ step n 0
  refine ⟨geometric, ?_⟩
  apply squeeze_zero (fun n => tvDist_nonneg _ _ _) geometric
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).mul_const (tvDist Finset.univ p q)

end SlopMath.Contrib.DobrushinGeometricMixing
