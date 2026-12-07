import SlopMath.Roots.Numeric

namespace SlopMath.Contrib.IntervalArgmaxCertificate

open SlopMath.Roots.Numeric

def stmt_main : Prop :=
  ∀ {ι : Type} (I : ι → Interval) (w : ι),
    let mid := fun i => ((I i).lo + (I i).hi) / 2
    let separated := ∀ j, j ≠ w → (I j).hi < (I w).lo
    let robust := ∀ y : ι → ℝ, (∀ i, (I i).Mem (y i)) → ∀ j, j ≠ w → y j < y w
    (separated ↔ robust) ∧
    (separated ↔ ∀ j, j ≠ w → (I w).width + (I j).width < 2 * (mid w - mid j)) ∧
    (∀ δ : ℝ, 0 < δ → (∀ j, j ≠ w → mid j + δ ≤ mid w) →
      (∀ i, (I i).width < δ) → robust)

end SlopMath.Contrib.IntervalArgmaxCertificate
