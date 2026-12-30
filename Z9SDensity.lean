import Z9SBase
import BLTail
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


open CX

def density (P : Measure ℝ) (w t : ℝ) :=
  CX.p P (fun x => x/w) (t/w) / w

variable [IsProbabilityMeasure P]

theorem smooth_density (hw : 0 < w) :
    smooth P w = volume.withDensity (fun t => ENNReal.ofReal (density P w t)) := by
  let X : ℝ → ℝ := fun x => x/w
  have hx : Measurable X := measurable_id.div_const _
  have hg : Measurable (fun z : ℝ × ℝ => z.1+w*z.2) := by fun_prop
  have hd := ((integrable_comp_div_iff (CX.p P X) hw.ne').mpr (CX.p_int P hx)).div_const w
  letI : IsProbabilityMeasure (smooth P w) := isProbabilityMeasure_map hg.aemeasurable
  ext A hA
  let φ := A.indicator (1 : ℝ → ℝ)
  have hf : Measurable φ := measurable_const.indicator hA
  have hi : Integrable (φ ∘ (fun z : ℝ × ℝ => z.1+w*z.2)) (P.prod noise) :=
    ((integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mp
      (show Integrable φ (smooth P w) from (integrable_const (1:ℝ)).indicator hA))
  have he : (fun t => φ (w*t)) ∘ Z X = φ ∘ (fun z : ℝ × ℝ => z.1+w*z.2) := by
    ext z
    simp only [Function.comp_apply,Z,X,mul_add,mul_div_cancel₀ _ hw.ne']
  have hw₁ := CX.weighted (μ:=P) hx
    (show Measurable (fun t => φ (w*t)) from hf.comp (measurable_const.mul measurable_id))
    (by rw [he]; exact hi)
  have ht : (smooth P w).real A = ∫ x in A, density P w x := by
    rw [←integral_indicator_one hA,←integral_indicator hA,smooth,
      integral_map hg.aemeasurable hf.aestronglyMeasurable]
    change (∫ z, (φ ∘ (fun z : ℝ × ℝ => z.1+w*z.2)) z ∂P.prod noise) = _
    rw [←he]
    refine hw₁.symm.trans ?_
    have h₂ := Measure.integral_comp_div (fun t => p P X t * φ (w*t)) w
    rw [abs_of_pos hw,smul_eq_mul] at h₂
    apply mul_left_cancel₀ hw.ne'
    rw [←h₂,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [density,X,φ,indicator,Pi.one_apply,mul_div_cancel₀ _ hw.ne']
    split <;> simp [mul_div_cancel₀ _ hw.ne']
  rw [←ofReal_measureReal,ht,withDensity_apply _ hA]
  exact ofReal_integral_eq_lintegral_ofReal hd.integrableOn
    (Eventually.of_forall (fun t => div_nonneg (p_nonneg _ _ _) hw.le))

theorem density_tail (hw : 0 < w) (t : ℝ) :
    (∫ x, BL.tail t x ∂smooth P w) - (∫ x, BL.tail t x ∂P) = density P w t * w := by
  have hg : Measurable (fun z : ℝ × ℝ => z.1+w*z.2) := by fun_prop
  have h₁ := BL.tail_int (μ:=P.prod noise) hg t
  have h₂ : Integrable (BL.tail t) P := BL.tail_int measurable_id t
  rw [smooth,integral_map hg.aemeasurable (BL.tail_meas t).aestronglyMeasurable,
    integral_prod _ h₁,←integral_sub h₁.integral_prod_left h₂,
    density,div_mul_cancel₀ _ hw.ne',p_eq (show Measurable (fun x : ℝ => x/w) by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  have he : (fun u => BL.tail t (x+w*u)) = fun u => BL.tail (t/w) (x/w+u) := by
    ext u
    simp only [BL.tail,div_lt_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne',mul_comm u]
  change (∫ u, BL.tail t (x+w*u) ∂noise)-BL.tail t x = k (x/w) (t/w)
  rw [he,BL.noise_tail,k,BL.tail]
  simp only [id_eq,div_le_div_iff_of_pos_right hw]
  by_cases h : x ≤ t
  · rw [if_pos h,if_neg (not_lt.mpr h),min_eq_right (Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr (div_le_div_of_nonneg_right h hw.le))),sub_zero]
  rw [if_neg h,if_pos (lt_of_not_ge h),min_eq_left (Real.one_le_exp_iff.mpr
    (sub_nonneg.mpr (div_le_div_of_nonneg_right (lt_of_not_ge h).le hw.le))),sub_self]

end Planar.Z9S