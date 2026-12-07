import SlopMath.Roots.Numeric
import SlopMath.Roots.Spectral

namespace SlopMath.Targets.T004_LyapunovPerturbedStability

open SlopMath.Roots.Spectral

/-- Open Target T004 (Bridge `Spectral` ↔ `Numeric`):
Input-to-state stability for a perturbed discrete-time contraction: if exact dynamics decay by
`ρ ∈ [0, 1)` and each step incurs additive disturbance at most `ε`, the iterates stay bounded by
`ρ^n * V x + ε / (1 - ρ)`. -/
def target : Prop :=
  ∀ {α : Type} (f : α → α) (V : α → ℝ) (ρ ε : ℝ),
    0 ≤ ρ →
    ρ < 1 →
    0 ≤ ε →
    (∀ x, V (f x) ≤ ρ * V x + ε) →
    ∀ n : ℕ, ∀ x : α, V (f^[n] x) ≤ ρ ^ n * V x + ε / (1 - ρ)

end SlopMath.Targets.T004_LyapunovPerturbedStability
