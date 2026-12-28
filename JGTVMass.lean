import JGTVGeometric

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem mass_positive (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) : 0<mass n s c :=
  BP.mass_pos (high_arc s hc) hs

theorem mass_mono (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (hb : c≤b) :
    mass n s c ≤ mass n s b := by
  rw [← weight_mass,← weight_mass]
  apply setIntegral_mono_on (weight_int hs hc) (weight_int hs (hc.trans hb)) measurableSet_Ioi
  intro y hy
  have hp := T_pos s (show 0<y from hy)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg hp.le hc) (add_le_add_left hb _) _)
    (Real.exp_pos _).le

theorem lift_mass (hf : Law s f) : (∫ y in Ioi 0, V.lift f y) = 1 := by
  letI := hf.sampling_prob
  have hi := CX.p_int (sampling f) (CX.info_meas hf)
  have h := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) hi
  have hz : (∫ y in Iio 0, V.lift f y) = 0 := by
    rw [setIntegral_congr_fun (f:=V.lift f) measurableSet_Iio (g:=fun _ => 0)
      (fun y hy => CX.p_zero (CX.info_nn hf) (t:=y) hy),integral_zero]
  rw [compl_Iic,integral_Iic_eq_integral_Iio,CX.p_mass _ (CX.info_meas hf)] at h
  unfold V.lift at hz
  rwa [hz,zero_add] at h

theorem mass_gap (hf : Law s f) (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (v : ℝ) :
    |1-v*mass n s c| ≤ amplitude f s c v := by
  have h : (∫ y in Ioi 0, V.lift f y - v*weight n s c y) = 1-v*mass n s c := by
    rw [integral_sub (V.lift_int hf).integrable ((weight_int hs hc).integrable.const_mul _),
      integral_const_mul,lift_mass hf,weight_mass]
  rw [← h]
  exact abs_integral_le_integral_abs

theorem amplitude_nonneg (f : Space n → ℝ) (s c v : ℝ) :
    0 ≤ amplitude f s c v := integral_nonneg (fun _ => abs_nonneg _)

theorem scale_control (hf : Law s f) (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (hv : 0≤v) :
    v ≤ (1+amplitude f s c v)/mass n s 0 := by
  rw [le_div_iff₀ (mass_positive hs le_rfl)]
  linarith only [mul_le_mul_of_nonneg_left (mass_mono hs le_rfl hc) hv,
    (neg_le_abs _).trans (mass_gap hf hs hc v)]

/-- A normalized flat lift bound may be used whenever the comparison scale
is already controlled independently. -/
theorem compare_normalized (hf : Law s f) (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (v : ℝ) :
    amplitude f s c v ≤ 2 * V.tv (V.lift f) (V.flat n s c) + |1-v*mass n s c| := by
  let w := (mass n s c)⁻¹
  have hp := mass_positive hs hc
  have he : V.flat n s c = fun y => w*weight n s c y := by
    funext y
    simp only [V.flat,w,mass,weight,div_eq_inv_mul]
  have ht : 2 * V.tv (V.lift f) (V.flat n s c) = amplitude f s c w := by
    rw [V.tv,he]
    unfold amplitude
    ring
  rw [ht]
  have hI : |1-v*mass n s c| = ∫ y in Ioi 0, |w-v| * weight n s c y := by
    rw [integral_const_mul,weight_mass,← abs_of_pos hp,← abs_mul,sub_mul,abs_of_pos hp,
      show w*mass n s c=1 from inv_mul_cancel₀ hp.ne']
  rw [hI,amplitude,amplitude,← integral_add (amplitude_int hf hs hc w).integrable
    ((weight_int hs hc).integrable.const_mul _)]
  refine setIntegral_mono_on (amplitude_int hf hs hc v)
    ((amplitude_int hf hs hc w).integrable.add ((weight_int hs hc).integrable.const_mul _))
      measurableSet_Ioi ?_
  intro y hy
  have h := abs_sub_le (V.lift f y) (w*weight n s c y) (v*weight n s c y)
  have hnn : 0 ≤ weight n s c y := mul_nonneg (Real.exp_pos _).le
    (pow_nonneg ((high_arc s hc).pos y hy).le n)
  rwa [← sub_mul,abs_mul,abs_of_nonneg hnn] at h

end Planar.JGTV
