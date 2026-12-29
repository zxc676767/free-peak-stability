import Z7LCross
import Z7LClip
import JAGamma
import JAAdd
import JAMoment
import BLTail
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000

open CX
variable {b x y : ℝ} {n : ℕ}

theorem bias (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ t, t * g t ∂law b) = b * ∫ t, g t ∂law (b+1) := by
  rw [integral_law hb,integral_law (by positivity),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only [density]
  rw [Real.Gamma_add_one hb.ne',show b+1-1 = (b-1)+1 by ring,Real.rpow_add ht,Real.rpow_one]
  field_simp
  ring

theorem gamma_lift (hn : 0 < n) :
    lifted (Center.cube n) (Center.W n 0) = law ((n:ℝ)+1) := by
  have he := (law_add (show 0 < (n:ℝ) by positivity) one_pos).map_eq
  rw [law_one,law_cube hn,← Measure.map_id (μ:=noise),
    Measure.map_prod_map _ _ (Center.W_measurable _ _) measurable_id,
    Measure.map_map (by fun_prop) ((Center.W_measurable _ _).prodMap measurable_id)] at he
  exact he

theorem step_call (hb : 0 < b) (a : ℝ) :
    (∫ t, max (t-a) 0 ∂law (b+1)) -
      (∫ t, max (t-a) 0 ∂law b) = 1-cdf (law (b+1)) a := by
  have hi : Integrable (fun t => t) (law b) := by simpa using raw_int hb 1
  have hi' : Integrable (fun t => t) (law (b+1)) := by simpa using raw_int (show 0 < b+1 by positivity) 1
  have hc : Integrable (fun t => max (t-a) 0) (law (b+1)) :=
    (hi'.sub (integrable_const a)).sup (integrable_const 0)
  have ht := BL.tail_int (μ:=law (b+1)) measurable_id a
  have he : (∫ t, BL.tail a t ∂law (b+1)) = 1-cdf (law (b+1)) a := by
    have hh : BL.tail a = (Iic a)ᶜ.indicator (fun _ => (1:ℝ)) := by
      ext t
      simp [BL.tail,indicator]
    rw [hh,integral_indicator measurableSet_Iic.compl,setIntegral_const,smul_eq_mul,mul_one,
      measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,cdf_eq_real]
  have hm : Measurable (cut a) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have hd : (∫ t, cut a t ∂law (b+1)) = ∫ t, max (t-a) 0 ∂law b := by
    have hk := (law_add hb one_pos).map_eq
    rw [law_one] at hk
    have h : lifted (law b) id = law (b+1) := hk
    rw [← h,lifted,BP.Z_density _ measurable_id,
      integral_withDensity_eq_integral_toReal_smul (p_meas _ measurable_id).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (p_nonneg _ _ _),smul_eq_mul]
    exact unlift_call measurable_id hi a
  have hfun (t : ℝ) : cut a t = max (t-a) 0 - BL.tail a t := by
    unfold cut BL.tail
    split
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith),sub_zero]
  simp_rw [hfun] at hd
  rw [integral_sub hc (show Integrable (BL.tail a) (law (b+1)) from ht),he] at hd
  linarith


theorem ramp_step (hb : 0 < b) (x y : ℝ) :
    (∫ t, ramp x y t ∂law (b+1)) - (∫ t, ramp x y t ∂law b) =
    cdf (law (b+1)) y - cdf (law (b+1)) x := by
  have hi {c : ℝ} (hc : 0 < c) (a : ℝ) :
      Integrable (fun t => max (t-a) 0) (law c) := by
    have hh : Integrable (fun t => t) (law c) := by simpa using raw_int hc 1
    exact (hh.sub (integrable_const a)).sup (integrable_const 0)
  have hp : 0 < b+1 := by positivity
  unfold ramp
  rw [integral_sub (hi hp x) (hi hp y), integral_sub (hi hb x) (hi hb y)]
  linarith only [step_call hb x,step_call hb y]

theorem ramp_bias (hb : 0 < b) (hxy : x ≤ y) :
    (∫ t, (t-b) * ramp x y t ∂law b) =
    b * (cdf (law (b+1)) y - cdf (law (b+1)) x) := by
  have hi : Integrable (fun t => t) (law b) := by simpa using raw_int hb 1
  have hr : Integrable (ramp x y) (law b) :=
    ((hi.sub (integrable_const x)).sup (integrable_const 0)).sub
      ((hi.sub (integrable_const y)).sup (integrable_const 0))
  have htr : Integrable (fun t => t*ramp x y t) (law b) := by
    refine (hi.norm.mul_const (y-x)).mono'
      (hi.aestronglyMeasurable.mul hr.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul,Real.norm_of_nonneg (ramp_one hxy _).1]
    exact mul_le_mul_of_nonneg_left (ramp_one hxy _).2 (norm_nonneg _)
  simp only [sub_mul]
  rw [integral_sub htr (hr.const_mul b),bias hb,integral_const_mul,← mul_sub,ramp_step hb]

end Planar.Z7
