import SlopMath.Roots.InfoOpt
import SlopMath.Roots.Numeric

namespace SlopMath.Contrib.SoftmaxArgmaxMargin

open SlopMath.Roots.InfoOpt SlopMath.Roots.Numeric

/-- Statement 1: Under uniform `ℓ_∞` logit error `≤ ε` and a winner margin `δ > 2ε`,
both the discrete argmax decision is strictly preserved and the winner's negative log-softmax
drifts by at most `2ε`. -/
def stmt_certified_softmax_argmax_and_nll : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x x' : ι → ℝ) (winner : ι) (δ ε : ℝ),
    s.Nonempty →
    winner ∈ s →
    2 * ε < δ →
    (∀ j, j ≠ winner → x winner ≥ x j + δ) →
    (∀ i, |x' i - x i| ≤ ε) →
    (∀ j, j ≠ winner → x' winner > x' j) ∧
      |negLogSoftmax s x' winner - negLogSoftmax s x winner| ≤ 2 * ε

/-- Statement 2: Under uniform `ℓ_∞` logit error `≤ ε`, every coordinate's softmax probability
ratio stays inside `[exp(-2ε), exp(2ε)]`. -/
def stmt_softmax_ratio_envelope : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x x' : ι → ℝ) (i : ι) (ε : ℝ),
    s.Nonempty →
    i ∈ s →
    (∀ j ∈ s, |x' j - x j| ≤ ε) →
    Real.exp (-(2 * ε)) * softmax s x i ≤ softmax s x' i ∧
      softmax s x' i ≤ Real.exp (2 * ε) * softmax s x i

end SlopMath.Contrib.SoftmaxArgmaxMargin
