import SlopMath.Roots.InfoOpt
import SlopMath.Roots.Sampling

namespace SlopMath.Targets.T001_PinskerFinite

open scoped BigOperators
open SlopMath.Roots.InfoOpt SlopMath.Roots.Sampling

/-- Open Target T001 (Bridge `InfoOpt` ↔ `Sampling`):
Finite-support Pinsker's inequality `2 * TV(p, q)^2 ≤ KL(p ‖ q)`. -/
def target : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p q : ι → ℝ),
    (∀ i ∈ s, 0 < p i) →
    (∀ i ∈ s, 0 < q i) →
    (∑ i ∈ s, p i = 1) →
    (∑ i ∈ s, q i = 1) →
    2 * (tvDist s p q) ^ 2 ≤ klDiv s p q

end SlopMath.Targets.T001_PinskerFinite
