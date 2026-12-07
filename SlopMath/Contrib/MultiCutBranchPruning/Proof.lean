import SlopMath.Contrib.MultiCutBranchPruning.Statement
import SlopMath.Contrib.LagrangianMultiCut.Proof

namespace SlopMath.Contrib.MultiCutBranchPruning
open SlopMath.Roots.CombinatorialOpt

theorem main : stmt_main := by
  classical
  intro α κ μ _ F B inc constraints cuts obj g lam hi hb hc subset feas dual cut prune
  let bound := B.sup' hb (fun x => cuts.inf' hc (cut x))
  have valid (x : α) (_ : x ∈ F) (hx : x ∈ B) : obj x ≤ bound := by
    obtain ⟨m, hm, hmin⟩ := Finset.exists_mem_eq_inf' hc (cut x)
    apply SlopMath.Contrib.LagrangianMultiCut.main constraints cuts obj g lam x bound hc
      (feas x hx) dual
    refine ⟨m, hm, ?_⟩
    change cut x m ≤ bound
    rw [← hmin]
    exact Finset.le_sup' (fun y => cuts.inf' hc (cut y)) hx
  have dominated := bnb_branch_dominated obj (· ∈ F) (· ∈ B) inc bound valid prune
  have leInc (x) (hx : x ∈ B) := dominated x (subset hx) hx
  refine ⟨leInc, le_antisymm ?_ ?_⟩
  · apply Finset.sup'_le
    intro x hx
    apply Finset.le_sup' obj
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hi
    · exact (Finset.mem_sdiff.mp h).1
  · apply Finset.sup'_le
    intro x hx
    by_cases inB : x ∈ B
    · exact (leInc x inB).trans (Finset.le_sup' obj (Finset.mem_insert_self _ _))
    · exact Finset.le_sup' obj (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx,inB⟩))
end SlopMath.Contrib.MultiCutBranchPruning
