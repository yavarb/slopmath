import SlopMath.Contrib.UniformBoundedHoeffding.Statement
import SlopMath.Contrib.HoeffdingFinite.Proof
import SlopMath.Contrib.UniformSubGaussianErrors.Proof

namespace SlopMath.Contrib.UniformBoundedHoeffding
open SlopMath.Roots.Concentration SlopMath.Roots.Sampling

theorem main : stmt_main := by
  classical
  intro ι D M f a b δ hM hab hδ hδ1 hf
  let g := fun k i => f k i - D.expect (f k)
  let v := (b-a)^2 / 4
  have signs (k : Fin M) : SubGaussian ι D (g k) v ∧
      SubGaussian ι D (fun i => -g k i) v := by
    let m := D.expect (f k)
    have hg : D.expect (g k) = 0 := by
      unfold FiniteDist.expect
      simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D.sum_eq_one, one_mul]
      exact sub_self _
    have hn : D.expect (fun i => -g k i) = 0 := by
      simpa [FiniteDist.expect, Finset.sum_neg_distrib] using congrArg Neg.neg hg
    constructor
    · have h := SlopMath.Contrib.HoeffdingFinite.main D (g k) (a-m) (b-m)
          (by linarith) hg (fun i hi => by dsimp [g,m]; exact ⟨sub_le_sub_right (hf k i hi).1 _, sub_le_sub_right (hf k i hi).2 _⟩)
      simpa [v, show b-m-(a-m) = b-a by ring] using h
    · have h := SlopMath.Contrib.HoeffdingFinite.main D (fun i => -g k i) (m-b) (m-a)
          (by linarith) hn (fun i hi => by dsimp [g,m]; obtain ⟨l,r⟩ := hf k i hi; constructor <;> linarith)
      simpa [v, show m-a-(m-b) = b-a by ring] using h
  refine ⟨?_, SlopMath.Contrib.UniformSubGaussianErrors.main D M g v δ hM
    (by dsimp [v]; positivity) hδ hδ1 signs⟩
  intro k u hu
  let E := fun (s : Bool) (i : ι) => if s then u ≤ g k i else u ≤ -g k i
  have cover (i : ι) : (∃ s ∈ (Finset.univ : Finset Bool), E s i) ↔ u ≤ |g k i| := by
    simp [E, le_abs', or_comm]
    exact or_congr_right ⟨fun h => by linarith, fun h => by linarith⟩
  have h := union_bound_finset D Finset.univ E
  simp only [cover] at h
  simp [E] at h
  have upper := subGaussian_tail_bound (signs k).1 hu
  have lower := subGaussian_tail_bound (signs k).2 hu
  have exponent : -(u^2) / (2*v) = -2 * u^2 / (b-a)^2 := by dsimp [v]; field_simp; ring
  rw [exponent] at upper lower
  change D.prob (fun i => u ≤ |g k i|) ≤ _
  linarith
end SlopMath.Contrib.UniformBoundedHoeffding
