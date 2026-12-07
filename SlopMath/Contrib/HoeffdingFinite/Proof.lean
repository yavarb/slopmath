import Mathlib.Probability.Moments.SubGaussian
import SlopMath.Targets.T003_HoeffdingLemma

namespace SlopMath.Contrib.HoeffdingFinite

open MeasureTheory ProbabilityTheory SlopMath.Roots.Concentration

theorem main : SlopMath.Targets.T003_HoeffdingLemma.target := by
  intro ι D f a b hab hmean hbound
  let atom := fun i => ENNReal.ofReal (D.weight i) • Measure.dirac (f i)
  let μ : Measure ℝ := ∑ i ∈ D.support, atom i
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.finsetSum_apply, atom, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg D.weight_nonneg, D.sum_eq_one, ENNReal.ofReal_one]⟩
  have integral_eq (g : ℝ → ℝ) : ∫ u, g u ∂μ = D.expect (fun i => g (f i)) := by
    change ∫ u, g u ∂(∑ i ∈ D.support, atom i) = _
    rw [integral_finsetSum_measure]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [atom, integral_smul_measure, ENNReal.toReal_ofReal (D.weight_nonneg i hi)]
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have bounded : ∀ᵐ u ∂μ, u ∈ Set.Icc a b := by
    apply ae_finsetSum_measure_iff.mpr
    intro i hi
    apply Measure.ae_smul_measure
    simpa using hbound i hi
  have centered : ∫ u, id u ∂μ = 0 := (integral_eq id).trans hmean
  have mg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable bounded centered
  refine ⟨by positivity, fun t _ => ?_⟩
  have h := mg.mgf_le t
  rw [mgf, integral_eq] at h
  convert h using 1
  congr 1
  simp [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
  <;> ring

end SlopMath.Contrib.HoeffdingFinite
