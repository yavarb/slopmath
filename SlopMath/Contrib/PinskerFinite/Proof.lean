import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import SlopMath.Targets.T001_PinskerFinite

namespace SlopMath.Contrib.PinskerFinite

open Set SlopMath.Roots.InfoOpt SlopMath.Roots.Sampling

private theorem scalar_bound (x : ℝ) (hx : 0 < x) :
    3 * (x - 1)^2 ≤ 2 * (x + 2) * (x * Real.log x - x + 1) := by
  let F := fun u : ℝ => 2 * u * (u + 2) * Real.log u - 5 * u^2 + 4 * u + 1
  let G := fun u : ℝ => (4 * u + 4) * Real.log u - 8 * u + 8
  have dF (u : ℝ) (hu : 0 < u) : HasDerivAt F (G u) u := by
    dsimp [F, G]
    convert ((((((hasDerivAt_id u).const_mul 2).mul ((hasDerivAt_id u).add_const 2)).mul
      (Real.hasDerivAt_log hu.ne')).sub (((hasDerivAt_id u).pow 2).const_mul 5)).add
      ((hasDerivAt_id u).const_mul 4)).add_const 1 using 1 <;> first | rfl | (simp only [id_eq, Pi.mul_apply]; field_simp [hu.ne']; ring)
  have dG (u : ℝ) (hu : 0 < u) :
      HasDerivAt G (4 * (Real.log u + u⁻¹ - 1)) u := by
    dsimp [G]
    convert ((((((hasDerivAt_id u).const_mul 4).add_const 4).mul
      (Real.hasDerivAt_log hu.ne')).sub ((hasDerivAt_id u).const_mul 8)).add_const 8) using 1 <;>
      first | rfl | (simp only [id_eq, Pi.mul_apply]; field_simp [hu.ne']; ring)
  have convex : ConvexOn ℝ (Ioi 0) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (fun u hu => (dF u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dF u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => (dG u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have hu' : 0 < u := interior_subset hu
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu')
    rw [Real.log_inv] at h
    linarith
  have hmin := convex.isMinOn_of_rightDeriv_eq_zero (x := 1) (by simp)
    (by rw [(dF 1 one_pos).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
        norm_num [G])
  have h := hmin hx
  dsimp [F] at h
  rw [Real.log_one] at h
  linarith only [h]

theorem main : SlopMath.Targets.T001_PinskerFinite.target := by
  intro ι s p q hp hq hpsum hqsum
  let d := fun i => p i + 2 * q i
  have hd (i) (hi : i ∈ s) : 0 < d i := by dsimp [d]; linarith [hp i hi, hq i hi]
  have point (i) (hi : i ∈ s) :
      |p i - q i|^2 / d i ≤ (2 / 3) * (p i * Real.log (p i / q i) - p i + q i) := by
    have h := scalar_bound (p i / q i) (div_pos (hp i hi) (hq i hi))
    rw [sq_abs, div_le_iff₀ (hd i hi)]
    dsimp [d]
    field_simp [ne_of_gt (hq i hi)] at h
    have hscaled := (div_le_div_iff_of_pos_right (sq_pos_of_pos (hq i hi))).mp h
    nlinarith only [hscaled]
  have cs := Finset.sq_sum_div_le_sum_sq_div s (fun i => |p i - q i|) hd
  have mass : ∑ i ∈ s, d i = 3 := by
    simp [d, Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, hqsum] <;> norm_num
  rw [mass] at cs
  have h := cs.trans (Finset.sum_le_sum point)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpsum, hqsum] at h
  unfold tvDist klDiv
  linarith only [h]

end SlopMath.Contrib.PinskerFinite
