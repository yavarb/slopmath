import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SlopMath.Roots.CombinatorialOpt

namespace SlopMath.Targets.T002_NemhauserWolseyGreedy

open SlopMath.Roots.CombinatorialOpt

/-- Open Target T002 (Extends `CombinatorialOpt.greedy_one_step_gap`):
The `(1 - (1 - 1/k)^k)` and `(1 - 1/e)` approximation guarantee for `k`-step greedy
maximization of a nonnegative, monotone, submodular set function. -/
def target : Prop :=
  ∀ {α : Type} [DecidableEq α] (f : Finset α → ℝ) (OPT : Finset α)
    (k : ℕ) (S : ℕ → Finset α),
    0 < k →
    OPT.card ≤ k →
    0 ≤ f ∅ →
    MonotoneSetFn f →
    Submodular f →
    S 0 = ∅ →
    (∀ t < k, ∃ eStar : α, S (t + 1) = insert eStar (S t) ∧
      ∀ e ∈ OPT, marginalGain f (S t) e ≤ marginalGain f (S t) eStar) →
    (1 - Real.exp (-1)) * f OPT ≤ f (S k)

end SlopMath.Targets.T002_NemhauserWolseyGreedy
