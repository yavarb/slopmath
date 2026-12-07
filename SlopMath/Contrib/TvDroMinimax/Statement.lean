import SlopMath.Roots.OnlineOpt

namespace SlopMath.Contrib.TvDroMinimax

open SlopMath.Roots.OnlineOpt

/-- Rational total variation distance `½ ∑_{i ∈ xs} |p i - q i|`. -/
def ratTV {Ω : Type} (xs : List Ω) (p q : Ω → Rat) : Rat :=
  tally xs (fun i => (p i - q i).abs) / 2

/-- Rational total-variation uncertainty ball around nominal simplex law `p`. -/
def TVBall {Ω : Type} (xs : List Ω) (p : Ω → Rat) (ε : Rat) (q : Ω → Rat) : Prop :=
  OnSimplex xs q ∧ ratTV xs p q ≤ ε

/-- Clipped dual objective `E_p[min(u, η)] - ε * (η - m)` for TV-DRO. -/
def clippedDual {Ω : Type} (xs : List Ω) (p u : Ω → Rat) (ε m η : Rat) : Rat :=
  linearGain xs p (fun i => min (u i) η) - ε * (η - m)

/-- Greedy removal from high-utility scenarios, splitting a boundary atom exactly. -/
def trimPlan {Ω : Type} [DecidableEq Ω] (p : Ω → Rat) (fallback : Ω) :
    List Ω → Rat → Ω × (Ω → Rat)
  | [], _ => (fallback, fun _ => 0)
  | x :: xs, b =>
    if b ≤ p x then (x, fun i => if i = x then b else 0)
    else
      let (k, tail) := trimPlan p fallback xs (b - p x)
      (k, fun i => if i = x then p x else tail i)

/-- Executable worst-case rational distribution and optimal dual threshold. -/
def tvSolution {Ω : Type} [DecidableEq Ω] (xs : List Ω) (p u : Ω → Rat) (j : Ω) (ε : Rat) :
    (Ω → Rat) × Rat :=
  let ys := xs.mergeSort (fun i k => decide (u k ≤ u i))
  let (k, r) := trimPlan p j ys ε
  (fun i => (p i - r i) + (if i = j then ε else 0), u k)

/-- Statement 1: Weak duality — every clipped dual threshold certifies a lower bound on
expected utility over the entire TV uncertainty ball. -/
def stmt_tv_dual_lower : Prop :=
  ∀ {Ω : Type} (xs : List Ω) (p q u : Ω → Rat) (ε m η : Rat),
    OnSimplex xs p →
    TVBall xs p ε q →
    ε ≤ 1 →
    (∀ i ∈ xs, m ≤ u i) →
    clippedDual xs p u ε m η ≤ linearGain xs q u

/-- Statement 2: Strong minimax duality — the executable solver `tvSolution` attains both
the worst-case distribution in the TV ball and the optimal dual threshold simultaneously. -/
def stmt_dro_tv_exact_dual : Prop :=
  ∀ {Ω : Type} [DecidableEq Ω] (xs : List Ω),
    xs.Nodup →
    ∀ (p u : Ω → Rat),
      OnSimplex xs p →
      ∀ (j : Ω),
        j ∈ xs →
        (∀ i ∈ xs, u j ≤ u i) →
        ∀ (ε : Rat),
          0 ≤ ε →
          ε ≤ 1 →
          let (q, η) := tvSolution xs p u j ε
          TVBall xs p ε q ∧
            linearGain xs q u = clippedDual xs p u ε (u j) η ∧
            (∀ q', TVBall xs p ε q' → linearGain xs q u ≤ linearGain xs q' u) ∧
            (∀ t, clippedDual xs p u ε (u j) t ≤ clippedDual xs p u ε (u j) η)

end SlopMath.Contrib.TvDroMinimax
