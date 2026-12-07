import SlopMath.Roots.Concentration

namespace SlopMath.Targets.T003_HoeffdingLemma

open scoped BigOperators
open SlopMath.Roots.Concentration

/-- Open Target T003 (Extends `Concentration.SubGaussian` & `subGaussian_tail_bound`):
Hoeffding's Lemma for finite distributions — any centered random variable taking values in
`[a, b]` with `a < b` satisfies the `SubGaussian` MGF bound with variance proxy `(b - a)^2 / 4`. -/
def target : Prop :=
  ∀ {ι : Type} (D : FiniteDist ι) (f : ι → ℝ) (a b : ℝ),
    a < b →
    D.expect f = 0 →
    (∀ i ∈ D.support, a ≤ f i ∧ f i ≤ b) →
    SubGaussian ι D f ((b - a) ^ 2 / 4)

end SlopMath.Targets.T003_HoeffdingLemma
