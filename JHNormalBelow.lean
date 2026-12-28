import JHTruncated
import JHAbsolute

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


instance normalBelow_prob (t : ℝ) : IsProbabilityMeasure (normalBelow t) := by
  constructor
  rw [normalBelow,HR.given,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
  refine ne_of_apply_ne ENNReal.toReal ?_
  rw [ENNReal.toReal_zero,← Measure.real,QE.normal_cdf]
  exact (phi_pos t).ne'

theorem normalBelow_int (t : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂normalBelow t) = (∫ x in Iic t, f x*TG.G x)/TG.H t := by
  rw [normalBelow,HR.given,integral_smul_measure,ENNReal.toReal_inv,← Measure.real,QE.normal_cdf,
    ← integral_indicator measurableSet_Iic,QE.normal_int,smul_eq_mul,QC.Phi,
    show (fun x => (Iic t).indicator f x*TG.G x) = (Iic t).indicator (fun x => f x*TG.G x) by
      ext x;by_cases hx : x ∈ Iic t <;> simp [hx],
    integral_indicator measurableSet_Iic]
  field_simp [TG.K_pos.ne',(H_pos t).ne']
  ring

theorem xG_limit : Tendsto (fun x => x*TG.G x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hm := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  have he := (hm.const_mul 2).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,pow_one,TG.G,neg_div]
  field_simp
  ring

theorem G_below (t : ℝ) : (∫ x in Iic t, x*TG.G x) = -TG.G t := by
  rw [← TG.tail,eq_neg_iff_add_eq_zero,← setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi TG.G_first.integrableOn TG.G_first.integrableOn,
    Set.Iic_union_Ioi,setIntegral_univ,TG.mean_zero]

theorem G_below_sq (t : ℝ) : (∫ x in Iic t, x^2*TG.G x) = TG.H t - t*TG.G t := by
  have hd (x : ℝ) (_ : x ∈ Iic t) :
      HasDerivAt (fun x => x*TG.G x) (TG.G x-x^2*TG.G x) x := by
    convert (hasDerivAt_id' x).mul (TG.G_deriv x) using 1
    ring
  have he : Tendsto (fun x => x*TG.G x) atBot (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,TG.G_neg,neg_zero,neg_neg] using
      (xG_limit.comp tendsto_neg_atBot_atTop).neg
  have hi : Integrable (fun x => TG.G x-x^2*TG.G x) := TG.G_int.sub (pow_int 2)
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hd hi.integrableOn he
  rw [integral_sub TG.G_int.integrableOn (pow_int 2).integrableOn,sub_zero] at h
  rw [TG.H]
  linarith

theorem normalBelow_var (t : ℝ) :
    (∫ x, x^2 ∂normalBelow t) - (∫ x, x ∂normalBelow t)^2 = w t := by
  rw [normalBelow_int,normalBelow_int,G_below,G_below_sq,w,h]
  field_simp [(H_pos t).ne']
  ring

theorem w_top : Tendsto w atTop (𝓝 1) := by
  have ht := xG_limit.div TG.H_limit TG.K_pos.ne'
  have hs := (TG.G_limit.div TG.H_limit TG.K_pos.ne').pow 2
  have hu := (ht.add hs).const_sub 1
  norm_num at hu
  apply hu.congr'
  filter_upwards with x
  rw [w,h]
  ring

end Planar.JH
