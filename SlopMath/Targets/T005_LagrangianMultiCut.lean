import SlopMath.Roots.CombinatorialOpt

namespace SlopMath.Targets.T005_LagrangianMultiCut

open scoped BigOperators
open SlopMath.Roots.CombinatorialOpt

/-- Open Target T005 (Extends `CombinatorialOpt.lagrangian_weak_duality`):
Exact soundness of taking the minimum across a nonempty finite family of dual multiplier vectors
(multi-cut Lagrangian / Benders outer approximation upper bound). -/
def target : Prop :=
  ∀ {α κ μ : Type} (constraints : Finset κ) (cuts : Finset μ)
    (obj : α → ℝ) (g : κ → α → ℝ) (lams : μ → κ → ℝ) (x : α) (B : ℝ),
    cuts.Nonempty →
    (∀ k ∈ constraints, g k x ≤ 0) →
    (∀ m ∈ cuts, ∀ k ∈ constraints, 0 ≤ lams m k) →
    (∃ m ∈ cuts, obj x - ∑ k ∈ constraints, lams m k * g k x ≤ B) →
    obj x ≤ B

end SlopMath.Targets.T005_LagrangianMultiCut
