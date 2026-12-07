import SlopMath.Roots.Numeric
import SlopMath.Roots.Spectral

namespace SlopMath.Contrib.RobustDiagonalDominance

open SlopMath.Roots.Numeric SlopMath.Roots.Spectral

def stmt_main : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (A E : Matrix ι ι ℝ) (ε : ι → ℝ),
    (∀ i j, |E i j| ≤ ε i) →
    (∀ i, ε i < (|A i i| - ∑ j ∈ Finset.univ.erase i, |A i j|) / Fintype.card ι) →
    (∀ i, ∑ j ∈ Finset.univ.erase i, |(A + E) i j| < |(A + E) i i|) ∧
    (∀ v : ι → ℝ, (A + E).mulVec v = 0 → v = 0)

end SlopMath.Contrib.RobustDiagonalDominance
