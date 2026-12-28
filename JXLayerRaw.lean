import NDHeight

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {p C : ℝ}

/-- Write a power moment using only a small lower-tail correction. This
is integrable even when t^(p-1) cannot be integrated by itself. -/
theorem layer_raw (hv : ∀ᵐ y ∂ν, y ∈ Ioc (0:ℝ) 1)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Iio t) ≤ C*t) (hp : -1 < p) :
    Integrable (fun t => t^(p-1) * cdfL ν t) unitM ∧
    (∫ y, y^p ∂ν) = 1 - p * (∫ t, t^(p-1) * cdfL ν t ∂unitM) := by
  let F := fun t => cdfL ν t / t
  have hn : Nice F := by
    refine ⟨(cdfL_measurable ν).div measurable_id,C,fun t ht => ?_⟩
    rw [abs_of_nonneg (div_nonneg (cdfL_mem ν t).1 ht.1.le)]
    exact (div_le_iff₀ ht.1).mpr (hl t ht)
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : ν.real (Ici t) = 1 - t*F t := by
    rw [← compl_Iio,measureReal_compl measurableSet_Iio,measureReal_univ_eq_one]
    simp [F,cdfL,mul_div_cancel₀ _ ht.1.ne']
  have hq : 0 < p+1 := by linarith
  have ha : (fun t => (p+1)*t^(p+1-1)*F t) =ᵐ[unitM]
      (fun t => (p+1)*(t^(p-1)*cdfL ν t)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    rw [add_sub_cancel_right,Real.rpow_sub_one ht.1.ne']
    unfold F
    ring
  constructor
  · have hi := ((hn.ir hq).congr ha).const_mul (1/(p+1))
    apply hi.congr
    filter_upwards with t
    rw [← mul_assoc,one_div,inv_mul_cancel₀ hq.ne',one_mul]
  · have hh := (Dimension.height_raw hn hv he hq).2
    rw [rho,integral_congr_ae ha,integral_const_mul,← mul_assoc (1/(p+1)),
      one_div,inv_mul_cancel₀ hq.ne',one_mul,add_sub_cancel_right] at hh
    rw [hh]
    ring

end Planar.JX
