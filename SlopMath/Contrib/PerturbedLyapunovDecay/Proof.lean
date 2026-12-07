import SlopMath.Targets.T004_LyapunovPerturbedStability

namespace SlopMath.Contrib.PerturbedLyapunovDecay

open SlopMath.Roots.Spectral

theorem main : SlopMath.Targets.T004_LyapunovPerturbedStability.target := by
  intro α f V ρ ε hρ hlt hε hstep n x
  let c := ε / (1 - ρ)
  have hc : c * (1 - ρ) = ε := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  have shifted (y : α) : V (f y) - c ≤ ρ * (V y - c) := by
    nlinarith only [hstep y, hc]
  have h := lyapunov_geometric_decay f (fun y => V y - c) hρ shifted n x
  have hnonneg : 0 ≤ ρ^n * c := mul_nonneg (pow_nonneg hρ _) (div_nonneg hε (sub_pos.mpr hlt).le)
  change V (f^[n] x) ≤ ρ^n * V x + c
  nlinarith only [h, hnonneg]

end SlopMath.Contrib.PerturbedLyapunovDecay
