import SlopMath.Contrib.AsymmetricLogitStability.Statement

namespace SlopMath.Contrib.AsymmetricLogitStability

open SlopMath.Roots.InfoOpt

theorem main : stmt_main := by
  intro ι s hs x y lo hi bounds i hi_mem
  let c := (lo + hi) / 2
  have centered (j) (hj : j ∈ s) : |x j - (y j + c)| ≤ (hi - lo) / 2 := by
    dsimp [c]
    exact abs_le.mpr ⟨by linarith [(bounds j hj).1], by linarith [(bounds j hj).2]⟩
  have h := negLogSoftmax_perturbation hs centered hi_mem
  have heq : negLogSoftmax s (fun j => y j + c) i = negLogSoftmax s y i := by
    simp only [negLogSoftmax, logSumExp_shift hs]
    ring
  rw [heq] at h
  linarith only [h]

theorem subsumes_theorem.{u_1} : stmt_main →
    ∀ {ι : Type u_1} {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ} {ε : ℝ},
    (∀ j ∈ s, |x j - y j| ≤ ε) → ∀ {i : ι}, i ∈ s →
    |negLogSoftmax s x i - negLogSoftmax s y i| ≤ 2 * ε := by
  intro h ι s hs x y ε hb i hi
  classical
  let e := Fintype.equivFin (↥s)
  let pull (z : ι → ℝ) (k : Fin (Fintype.card (↥s))) := z (e.symm k).1
  let k := e ⟨i, hi⟩
  have transfer (z : ι → ℝ) : negLogSoftmax Finset.univ (pull z) k = negLogSoftmax s z i := by
    have part : partitionFn Finset.univ (pull z) = partitionFn s z := by
      unfold partitionFn
      calc
        _ = ∑ j : ↥s, Real.exp (z j.val) := e.symm.sum_comp (fun j => Real.exp (z j.val))
        _ = _ := Finset.sum_attach s (fun j => Real.exp (z j))
    simp [negLogSoftmax, logSumExp, part, pull, k]
  have bounds (l) (_ : l ∈ Finset.univ) :
      -ε ≤ pull x l - pull y l ∧ pull x l - pull y l ≤ ε :=
    abs_le.mp (hb _ (e.symm l).property)
  have bound := h ⟨k, Finset.mem_univ k⟩ bounds (Finset.mem_univ k)
  rw [transfer x, transfer y] at bound
  linarith only [bound]

end SlopMath.Contrib.AsymmetricLogitStability
