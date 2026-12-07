import SlopMath.Contrib.TvDroMinimax.Statement

namespace SlopMath.Contrib.TvDroMinimax

open SlopMath.Roots.OnlineOpt

private theorem perm_sum {xs ys : List Rat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; grind only
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_zero {Ω : Type} (xs : List Ω) : tally xs (fun _ => (0 : Rat)) = 0 := by
  rw [tally_const, Rat.mul_zero]

private theorem loss_eq_tv {Ω : Type} (xs : List Ω) {p q : Ω → Rat}
    (hp : OnSimplex xs p) (hq : OnSimplex xs q) :
    tally xs (fun i => max 0 (p i - q i)) = ratTV xs p q := by
  have eq (i : Ω) : 2 * max 0 (p i - q i) = (p i - q i).abs + (p i - q i) := by
    by_cases h : 0 ≤ p i - q i
    · rw [Rat.abs_of_nonneg h, Rat.max_def, if_pos h]; grind only
    · rw [Rat.abs_of_nonpos (by grind), Rat.max_def, if_neg h]; grind only
  have e := tally_congr xs (fun i _ => eq i)
  rw [tally_scale, tally_add, tally_sub, hp.2, hq.2] at e
  unfold ratTV; grind only

theorem tv_dual_lower : stmt_tv_dual_lower := by
  intro Ω xs p q u ε m η hp hq rad low
  unfold clippedDual linearGain
  by_cases hη : m ≤ η
  · let loss := fun i => max 0 (p i - q i)
    have tv : tally xs loss ≤ ε := (loss_eq_tv xs hp hq.1) ▸ hq.2
    have row (i) (hi : i ∈ xs) :
        p i * min (u i) η - q i * u i ≤ (η - m) * loss i + m * (p i - q i) := by
      have ui := low i hi
      have l : 0 ≤ loss i := by simp only [loss, Rat.max_def]; split <;> grind
      have d : p i - q i ≤ loss i := by simp only [loss, Rat.max_def]; split <;> grind
      have c : m ≤ min (u i) η := by rw [Rat.min_def]; split <;> grind
      have e : min (u i) η ≤ η := by rw [Rat.min_def]; split <;> grind
      have f : min (u i) η ≤ u i := by rw [Rat.min_def]; split <;> grind
      have := Rat.mul_le_mul_of_nonneg_right d (show 0 ≤ min (u i) η - m by grind)
      have := Rat.mul_le_mul_of_nonneg_right (show min (u i) η - m ≤ η - m by grind) l
      have := Rat.mul_le_mul_of_nonneg_left f (hq.1.1 i hi)
      grind only
    have bound := tally_mono xs row
    rw [tally_sub, tally_add, tally_scale, tally_scale, tally_sub, hp.2, hq.1.2] at bound
    have := Rat.mul_le_mul_of_nonneg_left tv (show 0 ≤ η - m by grind)
    grind only
  · have point := tally_congr xs (f := fun i => p i * min (u i) η) (g := fun i => η * p i)
        (fun i hi => by have := low i hi; rw [Rat.min_def, if_neg (by grind)]; grind only)
    have down := tally_mono xs (f := fun i => m * q i) (g := fun i => q i * u i) (fun i hi => by
      have := Rat.mul_le_mul_of_nonneg_left (low i hi) (hq.1.1 i hi); grind only)
    rw [tally_scale, hp.2] at point
    rw [tally_scale, hq.1.2] at down
    have := Rat.mul_nonneg (show 0 ≤ 1 - ε by grind) (show 0 ≤ m - η by grind)
    grind only

private theorem singleton_sum {Ω : Type} [DecidableEq Ω] (xs : List Ω) (nd : xs.Nodup)
    (j : Ω) (hj : j ∈ xs) (b : Rat) :
    tally xs (fun i => if i = j then b else 0) = b := by
  have h := perm_sum ((List.perm_cons_erase hj).map (fun i => if i = j then b else (0 : Rat)))
  change tally xs _ = (if j = j then b else 0) + tally (xs.erase j) _ at h
  have z : tally (xs.erase j) (fun i => if i = j then b else 0) = 0 := by
    apply Eq.trans _ (sum_zero (xs.erase j))
    apply tally_congr
    intro i hi; rw [if_neg (fun e => nd.not_mem_erase (e ▸ hi))]
  simpa only [if_true, z, Rat.add_zero] using h

private theorem trim_spec {Ω : Type} [DecidableEq Ω] (p u : Ω → Rat) (fallback : Ω)
    (xs : List Ω) (nd : xs.Nodup) (sort : xs.Pairwise (fun i j => u j ≤ u i))
    (ne : xs ≠ []) (nn : ∀ i ∈ xs, 0 ≤ p i) (b : Rat) (hb : 0 ≤ b) (cap : b ≤ tally xs p) :
    let (k, r) := trimPlan p fallback xs b
    k ∈ xs ∧ tally xs r = b ∧ ∀ i ∈ xs,
      0 ≤ r i ∧ r i ≤ p i ∧ (u k < u i → r i = p i) ∧ (u i < u k → r i = 0) := by
  induction xs generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    have sorted := List.pairwise_cons.mp sort
    change b ≤ p x + tally xs p at cap
    by_cases fits : b ≤ p x
    · simp only [trimPlan, if_pos fits]
      refine ⟨by simp, singleton_sum _ nd x (by simp) b, ?_⟩
      intro i hi
      by_cases eq : i = x
      · subst i; simp [hb, fits]
      · have tail := (List.mem_cons.mp hi).resolve_left eq
        have le := sorted.1 i tail
        simp [eq, nn i hi, show ¬u x < u i by grind]
    · have tailne : xs ≠ [] := by intro e; subst xs; change b ≤ p x + 0 at cap; grind
      have spec := ih hnd.2 sorted.2 tailne (fun i hi => nn i (by simp [hi]))
        (b - p x) (by grind) (by grind)
      obtain ⟨k, r, plan⟩ : ∃ k r, trimPlan p fallback xs (b - p x) = (k, r) := ⟨_, _, rfl⟩
      simp only [plan] at spec
      obtain ⟨hk, mass, ok⟩ := spec
      let take := fun i => if i = x then p x else r i
      have eq : tally xs take = tally xs r := tally_congr xs fun i hi =>
        if_neg (fun (e : i = x) => hnd.1 (e ▸ hi))
      simp only [trimPlan, if_neg fits, plan]
      refine ⟨by simp [hk], ?_, ?_⟩
      · change take x + tally xs take = b
        rw [eq, mass]; simp only [take, if_true]; grind only
      · intro i hi
        rcases List.mem_cons.mp hi with e | h
        · subst i; have le := sorted.1 k hk; have nonneg := nn x (by simp)
          simp [nonneg, show ¬u x < u k by grind]
        · simpa only [take, if_neg (fun (e : i = x) => hnd.1 (e ▸ h))] using ok i h

theorem dro_tv_exact_dual : stmt_dro_tv_exact_dual := by
  intro Ω _ xs nd p u hp j hj minimum ε nonneg rad
  let ys := xs.mergeSort (fun i k => decide (u k ≤ u i))
  have perm : ys.Perm xs := List.mergeSort_perm ..
  have sorted : ys.Pairwise (fun i k => u k ≤ u i) := by
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun i k => decide (u k ≤ u i))
      (by simp only [decide_eq_true_eq]; intro a b c h k; exact Rat.le_trans k h)
      (by intro a b; by_cases h : u b ≤ u a <;> simp [h, show ¬u b ≤ u a → u a ≤ u b by grind]) xs
  have transfer (f : Ω → Rat) : tally ys f = tally xs f := perm_sum (perm.map f)
  have ne : ys ≠ [] := by have := perm.mem_iff.mpr hj; intro h; simp [h] at this
  have spec := trim_spec p u j ys (perm.nodup_iff.mpr nd) sorted ne
    (fun i hi => hp.1 i (perm.mem_iff.mp hi)) ε nonneg (by rw [transfer, hp.2]; exact rad)
  obtain ⟨k, r, plan⟩ : ∃ k r, trimPlan p j ys ε = (k, r) := ⟨_, _, rfl⟩
  simp only [plan] at spec
  obtain ⟨_, removed, ok⟩ := spec
  rw [transfer] at removed
  let add := fun i => if i = j then ε else 0
  let q := fun i => (p i - r i) + add i
  have added : tally xs add = ε := singleton_sum xs nd j hj ε
  have addnn (i) : 0 ≤ add i := by simp only [add]; split <;> grind
  have good (i) (hi : i ∈ xs) := ok i (perm.mem_iff.mpr hi)
  have prob : OnSimplex xs q := by
    refine ⟨fun i hi => ?_, ?_⟩
    · have := (good i hi).2.1; have := addnn i; dsimp [q]; grind only
    · dsimp only [q]; rw [tally_add, tally_sub, added, removed, hp.2]; grind only
  have ball : TVBall xs p ε q := by
    refine ⟨prob, ?_⟩
    rw [← loss_eq_tv xs hp prob, ← removed]
    apply tally_mono
    intro i hi
    have := (good i hi).1; have := addnn i; dsimp [q]; rw [Rat.max_def]; split <;> grind only
  have cash : tally xs (fun i => add i * u i) = ε * u j := by
    rw [← singleton_sum xs nd j hj (ε * u j)]
    apply tally_congr; intro i _; by_cases h : i = j <;> simp [add, h, Rat.zero_mul]
  have payoff : linearGain xs q u = clippedDual xs p u ε (u j) (u k) := by
    have row (i) (hi : i ∈ xs) :
        q i * u i = (p i * min (u i) (u k) - u k * r i) + add i * u i := by
      dsimp only [q]; rw [Rat.min_def]
      have h := good i hi
      split
      · rename_i hle
        by_cases e : u i = u k
        · rw [e]; grind only
        · rw [h.2.2.2 (by grind)]; grind only
      · rename_i hn; rw [h.2.2.1 (by grind)]; grind only
    unfold linearGain clippedDual
    rw [tally_congr xs row, tally_add, tally_sub, tally_scale, cash, removed]
    unfold linearGain; grind only
  have computed : tvSolution xs p u j ε = (q, u k) := by
    unfold tvSolution; change (match trimPlan p j ys ε with | (k, r) => _) = _
    rw [plan]
  rw [computed]
  exact ⟨ball, payoff,
    fun q' h => payoff ▸ tv_dual_lower xs p q' u ε (u j) (u k) hp h rad minimum,
    fun t => payoff ▸ tv_dual_lower xs p q u ε (u j) t hp ball rad minimum⟩

end SlopMath.Contrib.TvDroMinimax
