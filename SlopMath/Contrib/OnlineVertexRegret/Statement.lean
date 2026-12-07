import SlopMath.Roots.OnlineOpt

namespace SlopMath.Contrib.OnlineVertexRegret

open SlopMath.Roots.OnlineOpt

/-- Statement: Exact computable `O(√T)` regret bound against every fixed pure action `j ∈ xs`
for rational Euclidean online mirror descent on the simplex. -/
def stmt_omd_best_pure_action_regret : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (xs : List ι),
    xs ≠ [] →
    xs.Nodup →
    ∀ (B : Rat) (x : ι → Rat),
      OnSimplex xs x →
      ∀ (gs : List (ι → Rat)),
        (∀ g ∈ gs, ∀ i ∈ xs, -B ≤ g i ∧ g i ≤ B) →
        ∀ j ∈ xs,
          let n : Rat := gs.length.sqrt.succ
          tally gs (fun g => g j) - onlineGain xs (1 / n) x gs ≤
            n * (2 + (xs.length : Rat) * B * B) / 2

end SlopMath.Contrib.OnlineVertexRegret
