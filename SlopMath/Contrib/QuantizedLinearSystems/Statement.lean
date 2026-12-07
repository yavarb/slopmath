import SlopMath.Roots.Spectral

namespace SlopMath.Contrib.QuantizedLinearSystems

def stmt_main : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (A E : Matrix ι ι ℝ)
    (ε : ι → ℝ), (∀ i j, |E i j| ≤ ε i) →
    (∀ i, ε i < (|A i i| - ∑ j ∈ Finset.univ.erase i, |A i j|) / Fintype.card ι) →
    (∀ b : ι → ℝ, ∃! w : ι → ℝ, (A+E).mulVec w = b) ∧
    ∀ (v w : ι → ℝ) (η : ℝ), (∀ j, |w j-v j| ≤ η) → ∀ i,
      |(A+E).mulVec w i - A.mulVec v i| ≤
        ε i * (∑ j, |v j|) + (∑ j, |A i j|) * η + Fintype.card ι * ε i * η
end SlopMath.Contrib.QuantizedLinearSystems
