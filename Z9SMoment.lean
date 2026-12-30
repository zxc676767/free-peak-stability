import Z9SBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


theorem scaled_meas (hf : Law 0 f) (b : ℝ) : Measurable (scaled f b) :=
  (Z8A.std_meas hf).mul_const _

theorem law_prob (hf : Law 0 f) (b : ℝ) : IsProbabilityMeasure (law f b) := by
  letI := hf.sampling_prob
  exact isProbabilityMeasure_map (scaled_meas hf b).aemeasurable

theorem smooth_prob [IsProbabilityMeasure P] (w : ℝ) : IsProbabilityMeasure (smooth P w) :=
  isProbabilityMeasure_map (measurable_fst.add (measurable_const.mul measurable_snd)).aemeasurable

theorem law_moments (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : 0 < b) :
    Integrable (fun x => x) (law f b) ∧
    Integrable (fun x => x^2) (law f b) ∧
    (∫ x, x ∂law f b) = 0 ∧ (∫ x, x^2 ∂law f b) = b := by
  letI := hf.sampling_prob
  obtain ⟨i,j,_⟩ := hf.moments hn (by simp)
  have hz := scaled_meas hf b
  have im : Integrable (scaled f b) (sampling f) :=
    ((i.sub (integrable_const (BL.mean f))).div_const _).mul_const _
  have isq : Integrable (fun x => scaled f b x ^ 2) (sampling f) := by
    simp only [scaled,QC.standardized,mul_pow,div_pow]
    exact ((Ref.square_center i j (BL.mean f)).1.div_const _).mul_const _
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hz.aemeasurable).mpr im,
    (integrable_map_measure hm.aestronglyMeasurable hz.aemeasurable).mpr isq,?_,?_⟩
  · rw [law,integral_map hz.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable]
    simp only [scaled,QC.standardized,integral_mul_const,integral_div,
      integral_sub i (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
      BL.mean,sub_self,zero_div,zero_mul]
  rw [law,integral_map hz.aemeasurable hm.aestronglyMeasurable]
  simp only [scaled,QC.standardized,mul_pow,div_pow,Real.sq_sqrt hv.le,
    Real.sq_sqrt hb.le,integral_mul_const,integral_div]
  rw [show (∫ x, (information f x-BL.mean f)^2 ∂sampling f) = BL.variance f from rfl,
    div_self hv.ne',one_mul]

theorem smooth_moments [IsProbabilityMeasure P] (hi : Integrable (fun x => x) P)
    (hj : Integrable (fun x => x^2) P) (h₁ : (∫ x, x ∂P) = 0)
    (h₂ : (∫ x, x^2 ∂P) = b) (w : ℝ) :
    Integrable (fun x => x^2) (smooth P w) ∧
    (∫ x, x^2 ∂smooth P w) = b+2*w^2 := by
  have hq : Measurable (fun z : ℝ × ℝ => z.1+w*z.2) := by fun_prop
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  have ix := CX.fst_int hj
  have iy := CX.snd_int P (CX.noise_int_nat 2)
  have ixy := hi.mul_prod CX.noise_first
  have e : (fun z : ℝ × ℝ => (z.1+w*z.2)^2) =
      fun z => (z.1^2+(2*w)*(z.1*z.2)) + w^2*z.2^2 := by ext; ring
  rw [smooth,integrable_map_measure hm.aestronglyMeasurable hq.aemeasurable,
    integral_map hq.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def,e]
  refine ⟨(ix.add (ixy.const_mul _)).add (iy.const_mul _),?_⟩
  have ia : Integrable (fun z : ℝ × ℝ => z.1^2+(2*w)*(z.1*z.2)) (P.prod CX.noise) :=
    ix.add (ixy.const_mul _)
  rw [integral_add ia (iy.const_mul _),integral_add ix (ixy.const_mul _),integral_const_mul,
    integral_const_mul,integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun x : ℝ => x^2),
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),h₁,h₂,CX.noise_nat]
  norm_num [Nat.factorial]
  ring

end Planar.Z9S