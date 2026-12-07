import SlopMath.Contrib.UniformSubGaussianErrors.Statement

namespace SlopMath.Contrib.UniformSubGaussianErrors

open SlopMath.Roots.Concentration SlopMath.Roots.Sampling

theorem main : stmt_main := by
  classical
  intro ι D M f σSq δ hM hσ hδ hδ1 hsg
  let t := Real.sqrt (2 * σSq * Real.log (2 * M / δ))
  let bad := fun i => ∃ k, t ≤ |f k i|
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hratio : 1 < 2 * M / δ := (lt_div_iff₀ hδ).mpr (by linarith)
  have hprod := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hσ) (Real.log_pos hratio)
  have ht : 0 < t := Real.sqrt_pos.mpr hprod
  have tail : Real.exp (-(t^2) / (2 * σSq)) = δ / (2 * M) := by
    rw [show t^2 = _ from Real.sq_sqrt hprod.le, neg_div, mul_div_cancel_left₀ _ (by positivity : 2 * σSq ≠ 0),
      Real.exp_neg, Real.exp_log (zero_lt_one.trans hratio), inv_div]
  let E := fun (k : Fin M × Bool) (i : ι) => if k.2 then t ≤ f k.1 i else t ≤ -f k.1 i
  have each (k : Fin M × Bool) : D.prob (E k) ≤ δ / (2 * M) := by
    obtain ⟨k, b⟩ := k
    cases b
    · simpa [E, tail] using subGaussian_tail_bound (hsg k).2 ht
    · simpa [E, tail] using subGaussian_tail_bound (hsg k).1 ht
  have cover : (fun i => ∃ k ∈ (Finset.univ : Finset (Fin M × Bool)), E k i) = bad := by
    funext i
    apply propext
    constructor
    · rintro ⟨⟨k,b⟩, _, h⟩
      refine ⟨k, ?_⟩
      cases b
      · exact le_trans (by simpa [E] using h : t ≤ -f k i) (neg_le_abs _)
      · exact le_trans (by simpa [E] using h : t ≤ f k i) (le_abs_self _)
    · rintro ⟨k, hk⟩
      by_cases h : 0 ≤ f k i
      · exact ⟨(k,true), Finset.mem_univ _, by simpa [E, abs_of_nonneg h] using hk⟩
      · exact ⟨(k,false), Finset.mem_univ _, by simpa [E, abs_of_neg (lt_of_not_ge h)] using hk⟩
  have prob_congr {P Q : ι → Prop} [dP : DecidablePred P] [dQ : DecidablePred Q] (h : P = Q) :
      D.prob P = D.prob Q := by
    subst Q
    rw [Subsingleton.elim dP dQ]
  have nominal : D.prob bad ≤ δ := by
    calc
      _ = D.prob (fun i => ∃ k ∈ (Finset.univ : Finset (Fin M × Bool)), E k i) := prob_congr cover.symm
      _ ≤ ∑ k, D.prob (E k) := union_bound_finset D Finset.univ E
      _ ≤ ∑ _k : Fin M × Bool, δ / (2 * M) := Finset.sum_le_sum (fun k _ => each k)
      _ = δ := by simp [Fintype.card_prod] <;> field_simp <;> ring
  refine ⟨nominal, ?_⟩
  intro q _ hsum
  have drift := tvDist_event_bound (Finset.filter_subset bad D.support) hsum D.sum_eq_one
  have one := (abs_le.mp drift).2
  change (∑ i ∈ D.support.filter bad, q i) ≤ _
  change (∑ i ∈ D.support.filter bad, D.weight i) ≤ δ at nominal
  linarith only [one, nominal]

end SlopMath.Contrib.UniformSubGaussianErrors
