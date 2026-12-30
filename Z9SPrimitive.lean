import Z9SDensity
import Z9STube
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


variable [IsProbabilityMeasure ν] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure ν] in
theorem fiber_mass (hw : 0 < w) (ho : ∀ᵐ z ∂ν, z.1 ≤ z.2)
    (hc : Correction P (smooth P w) w m ν) (t : ℝ) :
    m*ν.real (fiber t) = density P w t := by
  have ht : Bounded (BL.tail t) := by
    refine ⟨1,fun x => ?_⟩
    unfold BL.tail
    split <;> simp
  have h := hc _ (BL.tail_meas t) ht
  have he : (fun z : ℝ × ℝ => BL.tail t (-z.1)-BL.tail t (-z.2)) =ᵐ[ν]
      (fiber t).indicator (1 : ℝ × ℝ → ℝ) := by
    filter_upwards [ho] with z hz
    simp only [fiber,indicator,mem_setOf_eq,mem_Ico,BL.tail,Pi.one_apply]
    by_cases h₁ : t < -z.2
    · simp [h₁,h₁.trans_le (neg_le_neg hz),h₁.not_le]
    simp [h₁,le_of_not_gt h₁]
  rw [integral_congr_ae he,integral_indicator_one (fiber_meas t),density_tail hw,
    mul_div_cancel_right₀ _ hw.ne'] at h
  exact h

theorem primitive (hw : 0 < w) (hm : 0 < m) (ho : ∀ᵐ z ∂ν, z.1 ≤ z.2)
    (hc : Correction P (smooth P w) w m ν) :
    Primitive (smooth P w) ν m := by
  apply primitive_of_fill hm
  rw [smooth_density hw,fill_measure hm]
  simp_rw [fiber_mass hw ho hc]

end Planar.Z9S