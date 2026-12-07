import SlopMath.Contrib.AsymmetricArgmaxCertificate.Statement
import SlopMath.Contrib.SoftmaxSamplingDrift.Proof
import SlopMath.Contrib.AsymmetricLogitStability.Proof
import SlopMath.Contrib.SoftmaxArgmaxMargin.Proof

namespace SlopMath.Contrib.AsymmetricArgmaxCertificate

theorem main : stmt_main := by
  intro ι s x y winner δ lo hi hw width margin error
  classical
  have drift := (SlopMath.Contrib.SoftmaxSamplingDrift.main s x y lo hi ⟨winner,hw⟩
    (fun i _ => error i)).2.2 {winner} (Finset.singleton_subset_iff.mpr hw)
  refine ⟨?_, SlopMath.Contrib.AsymmetricLogitStability.main ⟨winner,hw⟩
    (fun i _ => error i) hw, by simpa using drift⟩
  intro j hj
  linarith [(error winner).1, (error j).2, margin j hj]

theorem subsumes_theorem : stmt_main →
    SlopMath.Contrib.SoftmaxArgmaxMargin.stmt_certified_softmax_argmax_and_nll := by
  intro certificate ι s x y winner δ ε _ hw gap margin error
  have h := certificate s x y winner δ (-ε) ε hw (by linarith)
    margin (fun i => abs_le.mp (error i))
  exact ⟨h.1, by linarith only [h.2.1]⟩
end SlopMath.Contrib.AsymmetricArgmaxCertificate
