import SlopMath.Roots.Sampling
import Mathlib.Logic.Function.Iterate

namespace SlopMath.Contrib.PerturbedMarkovStability
open SlopMath.Roots.Sampling

def stmt_main : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (K L : ι → ι → ℝ) (ρ ε : ℝ),
    0 ≤ ρ → ρ < 1 → 0 ≤ ε →
    (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ i j, 0 ≤ L i j) → (∀ i, ∑ j, L i j = 1) →
    (∀ i j, tvDist Finset.univ (K i) (K j) ≤ ρ) →
    (∀ i, tvDist Finset.univ (L i) (K i) ≤ ε) →
    ∀ p q : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      let T := fun (H : ι → ι → ℝ) (u : ι → ℝ) j => ∑ i, u i * H i j
      ∀ n : ℕ, tvDist Finset.univ ((T L)^[n] p) ((T K)^[n] q) ≤
        ρ^n * tvDist Finset.univ p q + ε/(1-ρ)
end SlopMath.Contrib.PerturbedMarkovStability
