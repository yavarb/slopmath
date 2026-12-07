import SlopMath.Contrib.SplitConformalCoverage.Statement

namespace SlopMath.Contrib.SplitConformalCoverage

open SlopMath.Roots.OnlineOpt

private theorem order_iff (xs : List Rat) (sorted : xs.Pairwise (· ≤ ·)) (y : Rat) (r : Nat) :
    covered xs[r]? y = true ↔ xs.countP (· < y) ≤ r := by
  induction xs generalizing r with
  | nil => simp [covered]
  | cons a xs ih =>
    obtain ⟨low, ordered⟩ := List.pairwise_cons.mp sorted
    by_cases lt : a < y
    · cases r with
      | zero => simp [covered, lt, Rat.not_le.mpr lt]
      | succ r => simpa [List.countP_cons, lt] using ih ordered r
    · have zero := (List.countP_eq_zero (l := xs) (p := (· < y))).mpr
          (fun x hx => by have := low x hx; simp; grind only)
      cases r with
      | zero => simp [covered, zero, lt, Rat.not_lt.mp lt]
      | succ r => simpa [List.countP_cons, zero, lt] using ih ordered r

private theorem sorted_scores (xs : List Rat) : (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  simpa using List.pairwise_mergeSort (le := fun a b : Rat => decide (a ≤ b))
    (fun a b c => by simp; exact Rat.le_trans) (fun a b => by simp; grind only) xs

private theorem erase_rank (s : List Rat) (i : Nat) (hi : i < s.length) :
    (s.eraseIdx i).countP (· < s[i]) = s.countP (· < s[i]) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.countP_cons]
      rw [ih]

private theorem enough_ranks (s : List Rat) (r : Nat) (hr : r < s.length) :
    r + 1 ≤ s.countP (fun y => s.countP (· < y) ≤ r) := by
  let xs := s.mergeSort (· ≤ ·)
  have perm : xs.Perm s := List.mergeSort_perm ..
  let good := fun (y : Rat) => decide (s.countP (· < y) ≤ r)
  change r + 1 ≤ s.countP good
  rw [← perm.countP_eq good, ← List.take_append_drop (r + 1) xs, List.countP_append]
  have len : (xs.take (r + 1)).length = r + 1 := by
    simp [List.length_take, perm.length_eq, Nat.min_eq_left (by omega : r + 1 ≤ s.length)]
  have first : (xs.take (r + 1)).countP good = (xs.take (r + 1)).length := by
    apply List.countP_eq_length.mpr
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_take]
    have ix : i < xs.length := by have := perm.length_eq; omega
    have ok : covered xs[i]? xs[i] = true := by simp [List.getElem?_eq_getElem ix, covered]
    have rank := (order_iff xs (sorted_scores s) xs[i] i).mp ok
    rw [perm.countP_eq] at rank
    simp only [good, decide_eq_true_eq]; omega
  omega

private theorem tally_indicator_eq_countP {α : Type} (xs : List α) (p : α → Bool) :
    tally xs (fun a => if p a then 1 else 0) = (xs.countP p : Rat) := by
  induction xs with
  | nil => simp [tally]
  | cons a as ih =>
    change (if p a then (1 : Rat) else 0) + tally as (fun x => if p x then 1 else 0) = _
    rw [ih, List.countP_cons]
    cases hp : p a
    · simp [Rat.zero_add]
    · simp only [↓reduceIte, Rat.natCast_add]
      grind only

theorem split_conformal_coverage : stmt_split_conformal_coverage := by
  intro s r hr
  let good := fun y : Rat => decide (s.countP (· < y) ≤ r)
  have same (i : Fin s.length) :
      covered (quantile (s.eraseIdx i.val) r) s[i] = true ↔ good s[i] = true := by
    change covered (quantile (s.eraseIdx i.val) r) s[i.val] = true ↔ good s[i.val] = true
    unfold quantile good
    rw [order_iff _ (sorted_scores _) _ _, (List.mergeSort_perm ..).countP_eq, erase_rank s i i.isLt]
    simp
  have counts := List.countP_congr (l := List.finRange s.length) (fun i _ => same i)
  have enum : (List.finRange s.length).map (fun i => s[i]) = s := by
    rw [List.finRange, List.map_ofFn]; exact List.ofFn_getElem
  have mapped := congrArg (List.countP good) enum
  rw [List.countP_map] at mapped
  have lower := enough_ranks s r hr
  change r + 1 ≤ s.countP good at lower
  unfold splitCoverage
  rw [tally_indicator_eq_countP (List.finRange s.length)
        (fun i => covered (quantile (s.eraseIdx i.val) r) s[i])]
  rw [counts, show (List.finRange s.length).countP (fun i => good s[i]) = s.countP good from mapped]
  have den : 0 < (s.length : Rat) := Rat.natCast_pos.mpr (by omega)
  have scale : 0 ≤ (1 / (s.length : Rat)) := Rat.le_of_lt ((Rat.lt_div_iff den).mpr (by grind only))
  have bound := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lower) scale
  simpa only [Rat.div_def, Rat.one_mul] using bound

end SlopMath.Contrib.SplitConformalCoverage
