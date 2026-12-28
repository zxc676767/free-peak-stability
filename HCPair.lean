import HCResidual
import HCCone

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HC

variable {d : ℕ} {a b m q z r t x y T H : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R α B G : Ω → ℝ}

def pairing (μ : Measure Ω) (G R : Ω → ℝ) :=
  (∫ y, G y ∂μ)*(∫ y, R y ∂μ) - ∫ y, G y * R y ∂μ

omit [IsProbabilityMeasure μ] in
theorem absolute_pair (h : Integrable G μ) (hR : Integrable R μ)
    (hu : ∀ᵐ y ∂μ, |G y| ≤ H) :
    |∫ y, G y * R y ∂μ| ≤ H*(∫ y, |R y| ∂μ) := by
  have hi := hR.bdd_mul' (f:=G) (c:=H) h.1 (by simpa only [Real.norm_eq_abs] using hu)
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs (hR.abs.const_mul _) ?_)
  filter_upwards [hu] with y hy
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

theorem pair_bound (hd : 1 ≤ d) (hα : Integrable α μ) (hR : Integrable R μ)
    (hG : Integrable G μ) (hu : ∀ᵐ y ∂μ, |G y| ≤ H) (hH : 0 ≤ H)
    (hm : |(∫ y, R y ∂μ)-1| ≤ 6*T^2*t^2)
    (hw : (∫ y, |R y-1-(t/d)*α y| ∂μ) ≤ 10*T^2*t^2) :
    |t*(∫ y, G y * α y ∂μ) + d * pairing μ G R| ≤ 16*d*H*T^2*t^2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hu' : ∀ᵐ y ∂μ, ‖G y‖ ≤ H := by simpa only [Real.norm_eq_abs] using hu
  let W := fun y => R y - 1 - (t/(d:ℝ))*α y
  have hi : Integrable W μ := (hR.sub (integrable_const 1)).sub (hα.const_mul _)
  have hg : |∫ y, G y ∂μ| ≤ H := by
    have hh := abs_integral_le_integral_abs (f:=G) (μ:=μ)
    apply hh.trans
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono_ae hG.abs (integrable_const H) hu
  have h₁ := (absolute_pair hG hi hu).trans (mul_le_mul_of_nonneg_left hw hH)
  have h₂ := mul_le_mul hg hm (abs_nonneg _) hH
  rw [← abs_mul] at h₂
  have h₃ : (∫ y, G y * W y ∂μ) =
      (∫ y, G y * R y ∂μ) - (∫ y, G y ∂μ) - (t/d)*(∫ y, G y * α y ∂μ) := by
    have hG' : Integrable (fun y => G y * R y - G y) μ :=
      (hR.bdd_mul' hG.1 hu').sub hG
    unfold W
    simp only [mul_sub,mul_one,mul_left_comm (G _) (t/(d:ℝ))]
    rw [integral_sub hG' ((hα.bdd_mul' hG.1 hu').const_mul _),
      integral_sub (hR.bdd_mul' hG.1 hu') hG,integral_const_mul]
  have h₄ : t*(∫ y, G y * α y ∂μ) + d * pairing μ G R =
      d * ((∫ y, G y ∂μ)*((∫ y, R y ∂μ)-1) - (∫ y, G y * W y ∂μ)) := by
    rw [h₃,pairing]
    field_simp
    ring
  rw [h₄,abs_mul,abs_of_pos hd']
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₂ h₁)) hd'.le).trans ?_
  exact le_of_eq (by ring)

end Planar.HC

