import SlopMath.Roots.InfoOpt

namespace SlopMath.Contrib.AsymmetricLogitStability

open SlopMath.Roots.InfoOpt

def stmt_main : Prop :=
  ∀ {ι : Type} {s : Finset ι} (_hs : s.Nonempty) {x y : ι → ℝ} {lo hi : ℝ},
    (∀ j ∈ s, lo ≤ x j - y j ∧ x j - y j ≤ hi) →
    ∀ {i : ι}, i ∈ s → |negLogSoftmax s x i - negLogSoftmax s y i| ≤ hi - lo

end SlopMath.Contrib.AsymmetricLogitStability
