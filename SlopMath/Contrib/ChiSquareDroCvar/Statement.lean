import SlopMath.Roots.OnlineOpt

namespace SlopMath.Contrib.ChiSquareDroCvar

open SlopMath.Roots.OnlineOpt

/-- Finite-support rational variance under nominal simplex law `p`. -/
def ratVariance {Ω : Type} (xs : List Ω) (p u : Ω → Rat) : Rat :=
  linearGain xs p (fun i => (u i - linearGain xs p u) * (u i - linearGain xs p u))

/-- Pearson chi-square divergence `∑_{i ∈ xs} (q i - p i)^2 / p i`. -/
def chiSquared {Ω : Type} (xs : List Ω) (p q : Ω → Rat) : Rat :=
  tally xs (fun i => (q i - p i) * (q i - p i) / p i)

/-- Absolutely continuous Pearson chi-square uncertainty ball around nominal law `p`. -/
def ChiBall {Ω : Type} (xs : List Ω) (p : Ω → Rat) (ρ : Rat) (q : Ω → Rat) : Prop :=
  OnSimplex xs q ∧ (∀ i ∈ xs, p i = 0 → q i = 0) ∧ chiSquared xs p q ≤ ρ

/-- Statement 1: Sharp chi-square DRO expectation drift bound `(E_p[u] - E_q[u])^2 ≤ ρ * Var_p(u)`. -/
def stmt_dro_chi2_variance_bound : Prop :=
  ∀ {Ω : Type} (xs : List Ω) (p q u : Ω → Rat) (ρ : Rat),
    OnSimplex xs p →
    ChiBall xs p ρ q →
    (linearGain xs p u - linearGain xs q u) * (linearGain xs p u - linearGain xs q u) ≤
      ρ * ratVariance xs p u

/-- Statement 2: Lower-tail CVaR hinge certificate uniformly valid across a chi-square ball. -/
def stmt_dro_chi2_cvar_bound : Prop :=
  ∀ {Ω : Type} (xs : List Ω) (p q u : Ω → Rat) (ρ t α s : Rat),
    OnSimplex xs p →
    ChiBall xs p ρ q →
    0 < α →
    0 ≤ s →
    ρ * ratVariance xs p (fun i => max 0 (t - u i)) ≤ s * s →
    let loss := fun i => max 0 (t - u i)
    t - (linearGain xs p loss + s) / α ≤ t - linearGain xs q loss / α

end SlopMath.Contrib.ChiSquareDroCvar
