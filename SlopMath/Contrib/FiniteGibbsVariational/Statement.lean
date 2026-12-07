import SlopMath.Roots.InfoOpt
import SlopMath.Roots.Concentration

namespace SlopMath.Contrib.FiniteGibbsVariational

open SlopMath.Roots.InfoOpt SlopMath.Roots.Concentration

def stmt_main : Prop :=
  ∀ {ι : Type} (D : FiniteDist ι) (x : ι → ℝ),
    (∀ i ∈ D.support, 0 < D.weight i) →
    let s := D.support
    let u := fun i => Real.log (D.weight i) + x i
    let r := softmax s u
    let value := fun q : ι → ℝ => (∑ i ∈ s, q i * x i) - klDiv s q D.weight
    let optimum := Real.log (D.expect (fun i => Real.exp (x i)))
    logSumExp s u = optimum ∧
      (∀ q, (∀ i ∈ s, 0 ≤ q i) → (∑ i ∈ s, q i) = 1 → value q ≤ optimum) ∧
      (∀ i ∈ s, 0 < r i) ∧ (∑ i ∈ s, r i) = 1 ∧ value r = optimum

end SlopMath.Contrib.FiniteGibbsVariational
