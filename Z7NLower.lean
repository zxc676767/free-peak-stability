import QGGamma
import JISharp
import JHHalf
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open QG

/-- Local density error at a small fixed scale.  The auxiliary shape is the
standardized *lifted* gamma, whose value at the mode is normalized to one. -/
theorem small_error (hb : 0 < b) (hb' : b ≤ 1) (hx : |x| ≤ 1/4) :
    |TZ.E 0 b x - TG.G x| ≤ b/32 := by
  have hl {y : ℝ} (hy : |y| ≤ 1/4) : 1/2 ≤ 1+b*y := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hb.le,hb']
  have hp : 0 < 0 + b := by linarith
  have ht : 0 < 1+b*Ref.T 0 x := by
    simp [Ref.T]
    linarith [hl hx]
  obtain ⟨z,hz,he⟩ := TZ.H_error hb hp ht
  have hu := hz.trans hx
  have hv := hl hu
  have hw : 0 < 1+b*z := by linarith
  have hy : b*z^2/(1+b*z) ≤ b/8 := by
    rw [div_le_iff₀ hw, div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    nlinarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hv]
  have hd : |TZ.H 0 b x - (-(x^2)/2)| ≤ b/32 := by
    rw [show TZ.H 0 b x - (-(x^2)/2) = TZ.H 0 b x+x^2/2 by ring,he,abs_mul,
      score_eq hw,abs_of_nonneg (by positivity : 0 ≤ b*z^2/(1+b*z))]
    exact (mul_le_mul hy hx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [TZ.E_exp ht,TG.G,abs_le]
  refine ⟨?_,(exp_lip (TZ.H_nonpos hb hp ht)).trans hd⟩
  have h := exp_lip (show -(x^2)/2 ≤ 0 by nlinarith [sq_nonneg x]) (y:=TZ.H 0 b x)
  rw [abs_sub_comm] at h
  linarith only [h,hd]

theorem shape_error (hn : 0 < n) (hx : |x| ≤ 1/4) :
    |TS.shape n 0 x - TG.G x| ≤ (1/Real.sqrt (n:ℝ))/32 := by
  rw [param_eq hn]
  exact small_error (by positivity) ((div_le_one (by positivity)).mpr (root_large hn)) hx

theorem edge (hn : 16 ≤ n) (hx : |x| = 1/4) : TS.shape n 0 x ≤ 63/64 := by
  have hn' : 0 < n := by omega
  have hs : 4 ≤ Real.sqrt (n:ℝ) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by norm_num; exact_mod_cast hn)
  have hb : 1/Real.sqrt (n:ℝ) ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    simpa
  have hx' : x^2 = 1/16 := by rw [← sq_abs,hx]; norm_num
  have hg : TG.G x ≤ 32/33 := by
    rw [TG.G,hx',neg_div,Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact (by norm_num : ((32:ℝ)/33)⁻¹ ≤ 1/16/2+1).trans (Real.add_one_le_exp _)
  linarith only [(abs_le.mp (shape_error hn' hx.le)).2,hb,hg]

theorem local_area (hn : 0 < n) (hx : -(1/4) ≤ x) (hy : y ≤ 1/4) (hxy : y-x=1/4) :
    |((∫ u in Iic y, TS.shape n 0 u) - ∫ u in Iic x, TS.shape n 0 u)
       - (TG.H y - TG.H x)| ≤ (1/Real.sqrt (n:ℝ))/128 := by
  have h : x ≤ y := by linarith
  rw [TG.H,TG.H,intervalIntegral.integral_Iic_sub_Iic (shape_int hn).integrableOn
    (shape_int hn).integrableOn,intervalIntegral.integral_Iic_sub_Iic TG.G_int.integrableOn
    TG.G_int.integrableOn,intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    ← integral_sub (shape_int hn).integrableOn TG.G_int.integrableOn,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C:=(1/Real.sqrt (n:ℝ))/32)
    (by simp [Real.volume_Ioc]) ?_).trans_eq ?_
  · intro u hu
    rw [Real.norm_eq_abs]
    exact shape_error hn (abs_le.mpr ⟨hx.trans hu.1.le,hu.2.trans hy⟩)
  rw [Real.volume_real_Ioc,hxy, max_eq_left (by norm_num)]
  ring

open QG Dimension
theorem cdf_product (hn : 0 < n) (t : ℝ) :
    QC.cdf (JI.productExp n) t = TS.height n 0 * (∫ x in Iic t, TS.shape n 0 x) +
      TS.height n 0 / Real.sqrt (n:ℝ) * TS.shape n 0 t := by
  obtain ⟨_,hf,_,_,hm,hv⟩ := JI.sharp hn
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  rw [← QG.cdf_formula hn, TL.F, ← JH.S_gamma hn, ← JI.product_info,
    map_measureReal_apply (CX.info_meas hf) measurableSet_Iic, QC.cdf]
  congr 1
  ext x
  simp only [QC.standardized,hm,hv,mem_setOf_eq,mem_preimage,mem_Iic,
    div_le_iff₀ hp,sub_le_iff_le_add]
  rw [mul_comm,add_comm]

/-- Read the antisymmetry of gamma fluctuations at the three fixed cdf arguments. -/
theorem gamma_gap (hn : 16 ≤ n) :
    (TS.height n 0 / Real.sqrt (n:ℝ)) / 64 ≤
       2 * QC.cdf (JI.productExp n) 0 - QC.cdf (JI.productExp n) (-(1/4)) -
         QC.cdf (JI.productExp n) (1/4) := by
  have hn' : 0 < n := by omega
  have hz : TS.shape n 0 0 = 1 := by rw [param_eq hn',TZ.E_zero]
  have hl := (abs_le.mp (local_area hn' (x:=-(1/4)) (y:=0) le_rfl
    (by norm_num) (by norm_num))).1
  have hr := (abs_le.mp (local_area hn' (x:=0) (y:=1/4)
    (by norm_num) le_rfl (by norm_num))).2
  rw [TG.H_neg,TG.H_zero] at hl
  rw [TG.H_zero] at hr
  have hm := (height_pos hn').le
  have hp := div_nonneg hm (Real.sqrt_nonneg (n:ℝ))
  have h₁ := mul_le_mul_of_nonneg_left (edge hn (x:=-(1/4)) (by norm_num)) hp
  have h₂ := mul_le_mul_of_nonneg_left (edge hn (x:=1/4) (by norm_num)) hp
  rw [cdf_product hn',cdf_product hn',cdf_product hn',hz]
  rw [show TS.height n 0 / Real.sqrt (n:ℝ) = TS.height n 0 * (1/Real.sqrt (n:ℝ)) by ring] at h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hm,mul_le_mul_of_nonneg_left hr hm,h₁,h₂]

theorem gamma_kol (hn : 16 ≤ n) :
    (TS.height n 0 / 256) / Real.sqrt (n:ℝ) ≤ QC.kol (JI.productExp n) := by
  have ha (t : ℝ) := abs_le.mp (QC.kol_ge (JI.product_law n) t)
  have hh := JH.Phi_neg 0
  rw [neg_zero] at hh
  rw [div_right_comm]
  linarith only [gamma_gap hn,(ha 0).2,(ha (-(1/4))).1,(ha (1/4)).1,
    hh,JH.Phi_neg (1/4)]

theorem height_uniform (hn : 16 ≤ n) : 1 / (4*TG.K) ≤ TS.height n 0 := by
  have hn' : 0 < n := by omega
  have hs : 4 ≤ Real.sqrt (n:ℝ) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by norm_num; exact_mod_cast hn)
  have hk : 2 ≤ TG.K := by
    rw [TG.K_eq]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have he : err n ≤ 3/4 := by
    unfold err
    have h : 2/TG.K ≤ 1 := (div_le_one TG.K_pos).mpr hk
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := set_error hn' univ
  rw [setIntegral_univ,setIntegral_univ,shape_total hn'] at h
  change |1 - TS.height n 0 * TG.K| ≤ _ at h
  rw [div_le_iff₀ (mul_pos (by norm_num) TG.K_pos)]
  linarith only [(abs_le.mp h).2,he]

theorem uniform (hn : 16 ≤ n) :
    ND.Law 0 (JI.productExp n) ∧ BL.variance (JI.productExp n) = n ∧
    (1 / (1024 * TG.K)) / Real.sqrt (n:ℝ) ≤ QC.kol (JI.productExp n) := by
  obtain ⟨_,hf,_,_,_,hv⟩ := JI.sharp (show 0 < n by omega)
  refine ⟨hf,hv,le_trans ?_ (gamma_kol hn)⟩
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [show (1:ℝ)/(1024*TG.K)=(1/(4*TG.K))/256 by ring]
  exact div_le_div_of_nonneg_right (height_uniform hn) (by norm_num)

/-- The dimension term cannot be replaced by little-o uniformly, even at zero deficit. -/
theorem dimension_order :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ f : Space n → ℝ,
      ND.Law 0 f ∧ BL.variance f = n ∧ c / Real.sqrt (n:ℝ) ≤ QC.kol f := by
  refine ⟨1/(1024*TG.K),by have h := TG.K_pos; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  exact ⟨_,uniform hn⟩

end Planar.Z7N
