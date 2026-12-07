import SlopMath.Targets.T005_LagrangianMultiCut

namespace SlopMath.Contrib.LagrangianMultiCut

open SlopMath.Roots.CombinatorialOpt

theorem main : SlopMath.Targets.T005_LagrangianMultiCut.target := by
  intro α κ μ constraints cuts obj g lams x B _ feasible nonnegative witness
  obtain ⟨m, hm, hcut⟩ := witness
  exact (lagrangian_weak_duality constraints obj g (lams m) x feasible (nonnegative m hm)).trans hcut

end SlopMath.Contrib.LagrangianMultiCut
