import SlopMath.Roots.CombinatorialOpt
import Mathlib.Data.Finset.Lattice.Fold

namespace SlopMath.Contrib.MultiCutBranchPruning

def stmt_main : Prop :=
  ∀ {α κ μ : Type} [DecidableEq α] (F B : Finset α) (inc : α)
    (constraints : Finset κ) (cuts : Finset μ) (obj : α → ℝ)
    (g : κ → α → ℝ) (lam : μ → κ → ℝ) (hi : inc ∈ F) (hb : B.Nonempty)
    (hc : cuts.Nonempty), B ⊆ F →
    (∀ x ∈ B, ∀ k ∈ constraints, g k x ≤ 0) →
    (∀ m ∈ cuts, ∀ k ∈ constraints, 0 ≤ lam m k) →
    let cut := fun x m => obj x - ∑ k ∈ constraints, lam m k * g k x
    B.sup' hb (fun x => cuts.inf' hc (cut x)) ≤ obj inc →
    (∀ x ∈ B, obj x ≤ obj inc) ∧
      (insert inc (F \ B)).sup' (Finset.insert_nonempty _ _) obj =
        F.sup' ⟨inc,hi⟩ obj
end SlopMath.Contrib.MultiCutBranchPruning
