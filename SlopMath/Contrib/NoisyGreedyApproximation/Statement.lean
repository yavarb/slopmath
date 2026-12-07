import SlopMath.Roots.CombinatorialOpt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SlopMath.Contrib.NoisyGreedyApproximation
open SlopMath.Roots.CombinatorialOpt

def stmt_main : Prop :=
  ∀ {α : Type} [DecidableEq α] (f : Finset α → ℝ) (OPT : Finset α)
    (k : ℕ) (S : ℕ → Finset α) (ε : ℝ),
    0 < k → OPT.card ≤ k → 0 ≤ ε → 0 ≤ f ∅ → MonotoneSetFn f → Submodular f → S 0 = ∅ →
    (∀ t < k, ∃ e, S (t+1) = insert e (S t) ∧
      ∀ j ∈ OPT, marginalGain f (S t) j ≤ marginalGain f (S t) e + ε) →
    (1-Real.exp (-1))*f OPT - (k : ℝ)*ε ≤ f (S k)
end SlopMath.Contrib.NoisyGreedyApproximation
