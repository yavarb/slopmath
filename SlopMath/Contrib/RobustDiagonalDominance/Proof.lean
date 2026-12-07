import SlopMath.Contrib.RobustDiagonalDominance.Statement

namespace SlopMath.Contrib.RobustDiagonalDominance

open SlopMath.Roots.Numeric SlopMath.Roots.Spectral

theorem main : stmt_main := by
  intro ι _ _ _ A E ε herr hrad
  have dominant (i : ι) : ∑ j ∈ Finset.univ.erase i, |(A + E) i j| < |(A + E) i i| := by
    let off := Finset.univ.erase i
    have size : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have gap := (lt_div_iff₀ size).mp (hrad i)
    have one (j : ι) : abs (|(A + E) i j| - |A i j|) ≤ ε i := by
      calc
        _ ≤ |(A i j + E i j) - A i j| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |E i j| := by rw [add_sub_cancel_left]
        _ ≤ _ := herr i j
    have upper := (abs_le.mp ((abs_sum_sub_le off (fun j => |(A + E) i j|)
      (fun j => |A i j|)).trans (Finset.sum_le_sum (fun j _ => one j)))).2
    have lower := (abs_le.mp (one i)).1
    have count : (off.card : ℝ) + 1 = Fintype.card ι := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ i)
    simp only [Finset.sum_const, nsmul_eq_mul] at upper
    change ∑ j ∈ off, |(A + E) i j| < |(A + E) i i|
    change ε i * Fintype.card ι < |A i i| - ∑ j ∈ off, |A i j| at gap
    nlinarith only [upper, lower, gap, congrArg (fun z : ℝ => z * ε i) count]
  exact ⟨dominant, fun _ hv => diag_dominant_kernel_trivial _ dominant hv⟩

end SlopMath.Contrib.RobustDiagonalDominance
