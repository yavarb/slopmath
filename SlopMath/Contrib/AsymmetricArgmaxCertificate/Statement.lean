import SlopMath.Roots.InfoOpt
import Mathlib.Analysis.Real.Sqrt

namespace SlopMath.Contrib.AsymmetricArgmaxCertificate
open SlopMath.Roots.InfoOpt

def stmt_main : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x y : ι → ℝ) (winner : ι) (δ lo hi : ℝ),
    winner ∈ s → hi-lo < δ → (∀ j, j ≠ winner → x j + δ ≤ x winner) →
    (∀ i, lo ≤ y i - x i ∧ y i - x i ≤ hi) →
    (∀ j, j ≠ winner → y j < y winner) ∧
      |negLogSoftmax s y winner - negLogSoftmax s x winner| ≤ hi-lo ∧
      |softmax s y winner - softmax s x winner| ≤ Real.sqrt ((hi-lo)/2)
end SlopMath.Contrib.AsymmetricArgmaxCertificate
