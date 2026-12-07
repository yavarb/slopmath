import SlopMath.Roots.InfoOpt
import SlopMath.Roots.Concentration

namespace SlopMath.Contrib.FiniteEntropyTransport
open SlopMath.Roots.InfoOpt SlopMath.Roots.Concentration

def stmt_main : Prop :=
  ∀ {ι : Type} (D : FiniteDist ι) (q f : ι → ℝ) (a b : ℝ),
    (∀ i ∈ D.support, 0 < D.weight i) → (∀ i ∈ D.support, 0 ≤ q i) →
    (∑ i ∈ D.support, q i) = 1 → a < b → (∀ i ∈ D.support, a ≤ f i ∧ f i ≤ b) →
    ((∑ i ∈ D.support, q i * f i) - D.expect f)^2 ≤
      (b-a)^2 / 2 * klDiv D.support q D.weight
end SlopMath.Contrib.FiniteEntropyTransport
