import SlopMath.Contrib.ChiSquareDroCvar.Statement

namespace SlopMath.Contrib.ChiSquareDroCvar

open SlopMath.Roots.OnlineOpt

private theorem sq_nn (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind only

private theorem sum_nn {Ω : Type} (xs : List Ω) (f : Ω → Rat) (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ tally xs f := by
  have hz : tally xs (fun _ => (0 : Rat)) = 0 := by rw [tally_const, Rat.mul_zero]
  exact hz ▸ tally_mono xs h

private theorem weighted_cs {Ω : Type} (xs : List Ω) (p f g : Ω → Rat) (nn : ∀ i ∈ xs, 0 ≤ p i) :
    let A := linearGain xs p (fun i => f i * f i)
    let B := linearGain xs p (fun i => g i * g i)
    let C := linearGain xs p (fun i => f i * g i)
    C * C ≤ A * B := by
  intro A B C
  have poly (t : Rat) : 0 ≤ A - 2 * t * C + (t * t) * B := by
    have h := sum_nn xs (fun i => p i * ((f i - t * g i) * (f i - t * g i)))
      (fun i hi => Rat.mul_nonneg (nn i hi) (sq_nn _))
    have eq (i : Ω) : p i * ((f i - t * g i) * (f i - t * g i)) =
        (p i * (f i * f i) - (2 * t) * (p i * (f i * g i))) + (t * t) * (p i * (g i * g i)) := by
      grind only
    rwa [tally_congr xs (fun i _ => eq i), tally_add, tally_sub, tally_scale, tally_scale] at h
  have bp : 0 ≤ B := sum_nn xs _ (fun i hi => Rat.mul_nonneg (nn i hi) (sq_nn _))
  by_cases zero : B = 0
  · by_cases cz : C = 0
    · rw [zero, cz]; grind only
    · let t := (A + 1) / (2 * C)
      have eq : t * (2 * C) = A + 1 := Rat.div_mul_cancel (by grind)
      have h := poly t
      rw [zero] at h; grind only
  · let t := C / B
    have eq : t * B = C := Rat.div_mul_cancel zero
    have h := Rat.mul_le_mul_of_nonneg_right (poly t) bp
    have rewrite1 : (2 * t * C) * B = 2 * C * C := by
      rw [show 2 * t * C * B = 2 * C * (t * B) by grind only, eq]
    have rewrite2 : (t * t * B) * B = C * C := by
      rw [show t * t * B * B = (t * B) * (t * B) by grind only, eq]
    rw [show (A - 2 * t * C + t * t * B) * B = A * B - (2 * t * C) * B + (t * t * B) * B by grind only,
      rewrite1, rewrite2] at h
    grind only

private theorem within_radius {x s : Rat} (nonneg : 0 ≤ s) (bound : x * x ≤ s * s) : x ≤ s := by
  by_cases good : x ≤ s
  · exact good
  · have := Rat.mul_pos (show 0 < x - s by grind) (show 0 < x + s by grind); grind only

theorem dro_chi2_variance_bound : stmt_dro_chi2_variance_bound := by
  intro Ω xs p q u ρ nominal ball
  let f := fun i => (q i - p i) / p i
  let m := linearGain xs p u
  let g := fun i => u i - m
  have delta (i) (hi : i ∈ xs) : p i * f i = q i - p i := by
    by_cases z : p i = 0
    · rw [z, ball.2.1 i hi z]; grind only
    · rw [Rat.mul_comm]; exact Rat.div_mul_cancel z
  have aa : linearGain xs p (fun i => f i * f i) = chiSquared xs p q := by
    apply tally_congr; intro i hi
    rw [← Rat.mul_assoc, delta i hi]
    dsimp only [f]; simp only [Rat.div_def]; grind only
  have cc : linearGain xs p (fun i => f i * g i) = linearGain xs q u - m := by
    have eq (i) (hi : i ∈ xs) : p i * (f i * g i) = (q i * u i - p i * u i) - m * (q i - p i) := by
      rw [← Rat.mul_assoc, delta i hi]; dsimp only [g]; grind only
    unfold linearGain
    rw [tally_congr xs eq, tally_sub, tally_sub, tally_scale, tally_sub, nominal.2, ball.1.2]
    dsimp only [m, linearGain]; grind only
  have bound := weighted_cs xs p f g nominal.1
  dsimp only at bound
  change _ ≤ _ * ratVariance xs p u at bound
  rw [aa, cc] at bound
  have vnn : 0 ≤ ratVariance xs p u :=
    sum_nn xs _ (fun i hi => Rat.mul_nonneg (nominal.1 i hi) (sq_nn _))
  have up := Rat.mul_le_mul_of_nonneg_right ball.2.2 vnn
  dsimp only [m] at bound; grind only

theorem dro_chi2_cvar_bound : stmt_dro_chi2_cvar_bound := by
  intro Ω xs p q u ρ t α s nominal ball level nonneg buffer loss
  have b := Rat.le_trans (dro_chi2_variance_bound xs p q loss ρ nominal ball) buffer
  have h := within_radius (x := linearGain xs q loss - linearGain xs p loss) nonneg (by grind only)
  have hd : linearGain xs q loss / α ≤ (linearGain xs p loss + s) / α := by
    apply Rat.le_of_mul_le_mul_right (hc := level)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt level), Rat.div_mul_cancel (Rat.ne_of_gt level)]
    grind only
  grind only

end SlopMath.Contrib.ChiSquareDroCvar
