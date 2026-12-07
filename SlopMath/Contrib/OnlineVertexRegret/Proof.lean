import SlopMath.Contrib.OnlineVertexRegret.Statement

namespace SlopMath.Contrib.OnlineVertexRegret

open SlopMath.Roots.OnlineOpt

private theorem pure_vertex_onSimplex {ι : Type} [DecidableEq ι]
    (xs : List ι) (hnd : xs.Nodup) (j : ι) (hj : j ∈ xs) :
    OnSimplex xs (fun i => if i = j then 1 else 0) := by
  refine ⟨fun i _ => by dsimp only; split <;> decide +kernel, ?_⟩
  have hcount : ∀ ys : List ι, tally ys (fun i => if i = j then 1 else 0) = (ys.count j : Rat) := by
    intro ys
    induction ys with
    | nil => simp [tally]
    | cons i is ih =>
      change (if i = j then (1 : Rat) else 0) + tally is _ = _
      rw [ih, List.count_cons]
      by_cases e : i = j <;> simp [e, Rat.add_comm, Rat.add_zero]
  rw [hcount, hnd.count, if_pos hj]
  decide +kernel

private theorem linearGain_pure {ι : Type} [DecidableEq ι]
    (xs : List ι) (hnd : xs.Nodup) (j : ι) (hj : j ∈ xs) (g : ι → Rat) :
    linearGain xs (fun i => if i = j then 1 else 0) g = g j := by
  have hgo : ∀ ys : List ι, ys.Nodup →
      linearGain ys (fun i => if i = j then 1 else 0) g = if j ∈ ys then g j else 0 := by
    intro ys hys
    induction ys with
    | nil => simp [linearGain, tally]
    | cons i is ih =>
      have hpair := List.nodup_cons.mp hys
      change (if i = j then (1 : Rat) else 0) * g i + linearGain is _ g = _
      rw [ih hpair.2]
      by_cases e : i = j
      · subst e
        have hnot : i ∉ is := hpair.1
        simp [hnot, Rat.add_zero]
      · have hne : j ≠ i := fun h => e h.symm
        simp [e, hne, Rat.zero_add]
  rw [hgo xs hnd, if_pos hj]

theorem omd_best_pure_action_regret : stmt_omd_best_pure_action_regret := by
  intro ι _ xs hne hnd B x hx gs hbound j hj n
  have hu := pure_vertex_onSimplex xs hnd j hj
  have hreg := omd_sqrt_regret xs hne B x (fun i => if i = j then 1 else 0) hx hu gs hbound
  have hfixed : fixedGain xs (fun i => if i = j then 1 else 0) gs = tally gs (fun g => g j) := by
    unfold fixedGain tally
    exact congrArg List.sum (List.map_congr_left (fun g _ => linearGain_pure xs hnd j hj g))
  rw [hfixed] at hreg
  exact hreg

end SlopMath.Contrib.OnlineVertexRegret
