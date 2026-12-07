import SlopMath.Roots.InfoOpt
import SlopMath.Roots.Sampling
import Mathlib.Analysis.Real.Sqrt

namespace SlopMath.Contrib.SoftmaxSamplingDrift
open SlopMath.Roots.InfoOpt SlopMath.Roots.Sampling

def stmt_main : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x y : ι → ℝ) (lo hi : ℝ), s.Nonempty →
    (∀ i ∈ s, lo ≤ y i - x i ∧ y i - x i ≤ hi) →
    let p := softmax s y
    let q := softmax s x
    klDiv s p q ≤ hi-lo ∧ tvDist s p q ≤ Real.sqrt ((hi-lo)/2) ∧
      ∀ E ⊆ s, |(∑ i ∈ E, p i) - ∑ i ∈ E, q i| ≤ Real.sqrt ((hi-lo)/2)
end SlopMath.Contrib.SoftmaxSamplingDrift
