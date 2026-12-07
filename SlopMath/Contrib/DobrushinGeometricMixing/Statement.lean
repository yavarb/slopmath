import SlopMath.Roots.Sampling
import SlopMath.Roots.Spectral
import Mathlib.Analysis.SpecificLimits.Basic

namespace SlopMath.Contrib.DobrushinGeometricMixing

open SlopMath.Roots.Sampling SlopMath.Roots.Spectral Filter

def stmt_main : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ι → ℝ) (ρ : ℝ),
    0 ≤ ρ → ρ < 1 → (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ i j, tvDist Finset.univ (K i) (K j) ≤ ρ) →
    ∀ p q : ι → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    let T := fun (u : ι → ℝ) j => ∑ i, u i * K i j
    let d := fun n : ℕ => tvDist Finset.univ (T^[n] p) (T^[n] q)
    (∀ n, d n ≤ ρ^n * tvDist Finset.univ p q) ∧ Tendsto d atTop (nhds 0)

end SlopMath.Contrib.DobrushinGeometricMixing
