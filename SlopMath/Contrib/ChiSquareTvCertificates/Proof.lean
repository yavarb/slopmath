import SlopMath.Contrib.ChiSquareTvCertificates.Statement
import SlopMath.Contrib.TvDroMinimax.Proof
import SlopMath.Contrib.ChiSquareDroCvar.Proof
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SlopMath.Contrib.ChiSquareTvCertificates
open SlopMath.Roots.OnlineOpt SlopMath.Contrib.TvDroMinimax SlopMath.Contrib.ChiSquareDroCvar

theorem main : stmt_main := by
  intro Ω xs p q hp hq ac
  let sign := fun i => if 0 ≤ p i - q i then (1 : Rat) else -1
  let m := linearGain xs p sign
  let χ := chiSquared xs p q
  have χpos : 0 ≤ χ := by
    have h := tally_mono xs (f := fun _ => 0) (g := fun i => (q i-p i)*(q i-p i)/p i)
      (fun i hi => div_nonneg (mul_self_nonneg _) (hp.1 i hi))
    simpa [tally_const, χ, chiSquared] using h
  have drift : linearGain xs p sign - linearGain xs q sign = 2*ratTV xs p q := by
    unfold linearGain ratTV
    rw [← tally_sub]
    have eqn (i : Ω) : p i * sign i - q i * sign i = (p i-q i).abs := by
      dsimp only [sign]
      split
      · rw [Rat.abs_of_nonneg ‹_›]; ring
      · rw [Rat.abs_of_nonpos (le_of_not_ge ‹_›)]; ring
    rw [tally_congr xs (fun i _ => eqn i)]
    ring
  have variance : ratVariance xs p sign = 1-m*m := by
    have row (i : Ω) : p i * ((sign i-m)*(sign i-m)) =
        p i - (2*m)*(p i*sign i) + (m*m)*p i := by
      dsimp only [sign]
      split <;> ring
    change tally xs (fun i => p i * ((sign i-m)*(sign i-m))) = _
    rw [tally_congr xs (fun i _ => row i), tally_add, tally_sub, tally_scale, tally_scale, hp.2]
    change 1 - 2*m*m + m*m*1 = _
    ring
  have h := dro_chi2_variance_bound xs p q sign χ hp ⟨hq,ac,le_rfl⟩
  rw [drift, variance] at h
  have upper := mul_le_mul_of_nonneg_left (show 1-m*m ≤ 1 by nlinarith [sq_nonneg m]) χpos
  have bridge : 4*(ratTV xs p q)^2 ≤ χ := by nlinarith only [h,upper]
  refine ⟨bridge, ?_⟩
  intro u ρ ε floor η hχ hr he he1 low
  have budget : ratTV xs p q ≤ ε := by
    by_contra! hn
    nlinarith only [bridge.trans (hχ.trans hr), mul_pos (sub_pos.mpr hn) (by linarith : 0 < ratTV xs p q + ε)]
  exact tv_dual_lower xs p q u ε floor η hp ⟨hq,budget⟩ he1 low
end SlopMath.Contrib.ChiSquareTvCertificates
