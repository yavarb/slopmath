import SlopMath.Contrib.IntervalArgmaxCertificate.Statement

namespace SlopMath.Contrib.IntervalArgmaxCertificate

open SlopMath.Roots.Numeric

theorem main : stmt_main := by
  classical
  intro ι I w
  dsimp only
  constructor
  · constructor
    · intro hs y hy j hj
      exact (hy j).2.trans_lt ((hs j hj).trans_le (hy w).1)
    · intro robust j hj
      let y := fun i => if i = w then (I i).lo else (I i).hi
      have inside (i) : (I i).Mem (y i) := by
        by_cases h : i = w <;> simp [y, h, Interval.Mem, Interval.valid]
      simpa [y, hj] using robust y inside j hj
  constructor
  · constructor <;> intro h j hj <;> have gap := h j hj <;> unfold Interval.width at * <;> linarith only [gap]
  · intro δ _ hmargin hwidth y hy
    apply argmax_margin_stable _ y w hmargin
    intro i
    obtain ⟨hlo, hhi⟩ := hy i
    have hw := hwidth i
    unfold Interval.width at hw
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end SlopMath.Contrib.IntervalArgmaxCertificate
