import SlopMath.Contrib.TvDroMinimax.Statement
import SlopMath.Contrib.ChiSquareDroCvar.Statement

namespace SlopMath.Contrib.ChiSquareTvCertificates
open SlopMath.Roots.OnlineOpt SlopMath.Contrib.TvDroMinimax SlopMath.Contrib.ChiSquareDroCvar

def stmt_main : Prop :=
  ∀ {Ω : Type} (xs : List Ω) (p q : Ω → Rat),
    OnSimplex xs p → OnSimplex xs q → (∀ i ∈ xs, p i = 0 → q i = 0) →
    4 * (ratTV xs p q)^2 ≤ chiSquared xs p q ∧
    ∀ (u : Ω → Rat) (ρ ε m η : Rat), chiSquared xs p q ≤ ρ → ρ ≤ 4*ε^2 →
      0 ≤ ε → ε ≤ 1 → (∀ i ∈ xs, m ≤ u i) →
      clippedDual xs p u ε m η ≤ linearGain xs q u
end SlopMath.Contrib.ChiSquareTvCertificates
