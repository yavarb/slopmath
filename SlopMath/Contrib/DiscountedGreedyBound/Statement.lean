import SlopMath.Roots.CombinatorialOpt
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SlopMath.Contrib.DiscountedGreedyBound
open SlopMath.Roots.CombinatorialOpt

/-- A finite-horizon bound from an arbitrary starting set. The comparison
uses the average over the remaining comparator elements, in cross-multiplied
form so that the empty remainder needs no division. -/
def stmt_main : Prop :=
  ∀ {α : Type} [DecidableEq α] (f : Finset α → ℝ) (OPT : Finset α)
    (k N : ℕ) (S : ℕ → Finset α) (ε : ℕ → ℝ),
    0 < k → OPT.card ≤ k → MonotoneSetFn f → Submodular f →
    (∀ t < N, 0 ≤ ε t) →
    (∀ t < N, ∃ e, S (t + 1) = insert e (S t) ∧
      (∑ j ∈ OPT \ S t, marginalGain f (S t) j) ≤
        ((OPT \ S t).card : ℝ) * (marginalGain f (S t) e + ε t)) →
    let ρ := 1 - 1 / (k : ℝ)
    f OPT - f (S N) ≤ ρ ^ N * (f OPT - f (S 0)) +
      ∑ t ∈ Finset.range N, ρ ^ (N - (t + 1)) * ε t

end SlopMath.Contrib.DiscountedGreedyBound
