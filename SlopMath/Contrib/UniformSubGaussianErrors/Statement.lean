import SlopMath.Roots.Concentration
import SlopMath.Roots.Sampling
import Mathlib.Analysis.Real.Sqrt

namespace SlopMath.Contrib.UniformSubGaussianErrors

open SlopMath.Roots.Concentration SlopMath.Roots.Sampling

open scoped Classical in
def stmt_main : Prop :=
  ∀ {ι : Type} (D : FiniteDist ι) (M : ℕ) (f : Fin M → ι → ℝ) (σSq δ : ℝ),
    0 < M → 0 < σSq → 0 < δ → δ < 1 →
    (∀ k, SubGaussian ι D (f k) σSq ∧ SubGaussian ι D (fun i => -f k i) σSq) →
    let t := Real.sqrt (2 * σSq * Real.log (2 * M / δ))
    let bad := fun i => ∃ k, t ≤ |f k i|
    D.prob bad ≤ δ ∧
      ∀ q : ι → ℝ, (∀ i ∈ D.support, 0 ≤ q i) → (∑ i ∈ D.support, q i) = 1 →
        (∑ i ∈ D.support.filter bad, q i) ≤ δ + tvDist D.support q D.weight

end SlopMath.Contrib.UniformSubGaussianErrors
