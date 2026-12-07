import SlopMath.Roots.OnlineOpt

namespace SlopMath.Contrib.RationalMirrorDescentCCE
open SlopMath.Roots.OnlineOpt

/-- The first T states, including the initial state, under repeated updates. -/
def trajectory {σ : Type} (step : σ → σ) : Nat → σ → List σ
  | 0, _ => []
  | t+1, s => s :: trajectory step t (step s)

def stmt_main : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β)
    (U V : α → β → Rat) (B : Rat) (T : Nat) (p : α → Rat) (q : β → Rat),
    xs ≠ [] → ys ≠ [] → xs.Nodup → ys.Nodup → 0 < T →
    OnSimplex xs p → OnSimplex ys q →
    (∀ i ∈ xs, ∀ j ∈ ys, (-B ≤ U i j ∧ U i j ≤ B) ∧ (-B ≤ V i j ∧ V i j ≤ B)) →
    let n : Rat := T.sqrt.succ
    let row := fun (s : (α → Rat) × (β → Rat)) i => linearGain ys s.2 (U i)
    let col := fun (s : (α → Rat) × (β → Rat)) j => linearGain xs s.1 (fun i => V i j)
    let step := fun s => (omdStep xs (1/n) s.1 (row s), omdStep ys (1/n) s.2 (col s))
    let rounds := trajectory step T (p,q)
    (∀ s ∈ rounds, OnSimplex xs s.1 ∧ OnSimplex ys s.2) ∧
    (∀ a ∈ xs, tally rounds (fun s => row s a - linearGain xs s.1 (row s)) / T ≤
      n * (2 + (xs.length : Rat) * B * B) / (2*T)) ∧
    (∀ b ∈ ys, tally rounds (fun s => col s b - linearGain ys s.2 (col s)) / T ≤
      n * (2 + (ys.length : Rat) * B * B) / (2*T))
end SlopMath.Contrib.RationalMirrorDescentCCE
