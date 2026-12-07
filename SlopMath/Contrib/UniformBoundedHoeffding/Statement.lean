import SlopMath.Roots.Concentration
import SlopMath.Roots.Sampling

namespace SlopMath.Contrib.UniformBoundedHoeffding
open SlopMath.Roots.Concentration SlopMath.Roots.Sampling

open scoped Classical in
def stmt_main : Prop :=
  ∀ {ι : Type} (D : FiniteDist ι) (M : ℕ) (f : Fin M → ι → ℝ) (a b δ : ℝ),
    0 < M → a < b → 0 < δ → δ < 1 →
    (∀ k i, i ∈ D.support → a ≤ f k i ∧ f k i ≤ b) →
    (∀ k (u : ℝ), 0 < u → D.prob (fun i => u ≤ |f k i - D.expect (f k)|) ≤
      2 * Real.exp (-2 * u ^ 2 / (b - a) ^ 2)) ∧
    let t := Real.sqrt (2 * ((b - a)^2 / 4) * Real.log (2 * M / δ))
    let bad := fun i => ∃ k, t ≤ |f k i - D.expect (f k)|
    D.prob bad ≤ δ ∧ ∀ q : ι → ℝ, (∀ i ∈ D.support, 0 ≤ q i) →
      (∑ i ∈ D.support, q i) = 1 →
      (∑ i ∈ D.support.filter bad, q i) ≤ δ + tvDist D.support q D.weight
end SlopMath.Contrib.UniformBoundedHoeffding
