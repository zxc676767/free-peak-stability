import Z7DDefs
import JACoupled
import QEThird
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open Z7P QP
variable {c γ d e D u v : ℝ}

def core (c e : ℝ) := first c e - (∫ x, first c x ∂CX.noise)

theorem rad_pos (hD : 0 < D) (hn : 0 < n) : 0 < rad D n := by unfold rad;positivity
theorem rad_zero (hD : 0 < D) : Tendsto (rad D) atTop (𝓝 0) :=
  (((QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hD).const_div_atTop 1)

theorem log_ratio (hc : c < 1) (he : 0 ≤ e) (hd : 0 < d) :
    first c e / (1+d*first c e) ≤ L c d e / d ∧ L c d e / d ≤ first c e := by
  have h := first_mem hc he
  have hp : 0 < 1+d*first c e := scale_pos hd.le h.1
  rw [le_div_iff₀ hd,div_le_iff₀ hd,L,scale]
  constructor
  · rw [show first c e / (1+d*first c e) * d = 1 - (1+d*first c e)⁻¹ by
        field_simp;ring]
    exact Real.one_sub_inv_le_log_of_pos hp
  exact (Real.log_le_sub_one_of_pos hp).trans_eq (by ring)

theorem log_limit (hc : c < 1) (hD : 0 < D) (he : 0 ≤ e) :
    Tendsto (fun m => L c (rad D m) e / rad D m) atTop (𝓝 (first c e)) := by
  have h := (tendsto_const_nhds (x:=first c e)).div
    (((rad_zero hD).mul_const (first c e)).const_add 1) (by simp)
  simp only [zero_mul,add_zero,div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (log_ratio hc he (rad_pos hD hm)).1
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (log_ratio hc he (rad_pos hD hm)).2

theorem mean_limit (hc : c < 1) (hD : 0 < D) : Tendsto
    (fun m => M c (rad D m) / rad D m) atTop (𝓝 (∫ x, first c x ∂CX.noise)) := by
  simp only [M,←integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1) _ _ (integrable_const _)
  · filter_upwards [CX.noise_nonneg] with e he
    exact log_limit hc hD he
  · exact Eventually.of_forall fun _ => ((L_meas _ _).div_const _).aestronglyMeasurable
  filter_upwards [eventually_gt_atTop 0] with m hm
  filter_upwards [CX.noise_nonneg] with e he
  have hd := rad_pos hD hm
  have h := L_mem hc hd.le he
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h.1 hd.le)]
  exact (div_le_one hd).mpr h.2

theorem latent_limit (hc : c < 1) (hD : 0 < D) (γ : ℝ) (he : 0 ≤ e) :
    Tendsto (fun m => lat c γ (rad D m) m e / Real.sqrt (m:ℝ)) atTop
      (𝓝 (γ/D*core c e)) := by
  have hh := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (c*(e-1))
  have ht := hh.add (((log_limit hc hD he).sub (mean_limit hc hD)).const_mul (γ/D))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  dsimp only [lat,rad]
  have h : 0 < Real.sqrt (m:ℝ) := by positivity
  field_simp
  ring_nf
  simp [show Real.sqrt (m:ℝ)^3=(m:ℝ)*Real.sqrt m by
    rw [pow_succ,Real.sq_sqrt (Nat.cast_nonneg m)]]
  ring

open QE
def sum (c u v : ℝ) (ω : ℝ × ℝ) := v*core c ω.1 + u*ω.2

theorem sum_meas (c u v : ℝ) : Measurable (sum c u v) := by
  unfold sum core first
  fun_prop

def limitLaw (c u v : ℝ) : Measure ℝ := (CX.noise.prod normal).map (sum c u v)

instance limit_prob (c u v : ℝ) : IsProbabilityMeasure (limitLaw c u v) :=
  isProbabilityMeasure_map (sum_meas c u v).aemeasurable

theorem limit_cdf (c : ℝ) (hu : 0 < u) (v t : ℝ) :
    (limitLaw c u v).real (Iic t) = ∫ y, QC.Phi ((t-v*core c y)/u) ∂CX.noise := by
  let F := fun y => QC.Phi ((t-v*core c y)/u)
  have hf : Integrable F CX.noise := by
    have hm : Continuous F := QS.Phi_cont.comp
      (show Continuous (fun y => (t-v*core c y)/u) by unfold core first; fun_prop)
    exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_Phi _)
  rw [limitLaw,Measure.real,Measure.map_apply (sum_meas c u v) measurableSet_Iic]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have h := conditional_error (ν:=normal) (sum_meas c u v (measurableSet_Iic (a:=t))) hf
    (integrable_const (0:ℝ))
  rw [integral_zero] at h
  apply h
  intro y
  have he : Prod.mk y ⁻¹' (sum c u v ⁻¹' Iic t) = Iic ((t-v*core c y)/u) := by
    ext x
    simp only [preimage,mem_setOf_eq,mem_Iic,sum,le_div_iff₀ hu]
    constructor <;> intro h' <;> linarith
  rw [he,normal_cdf]
  simp [F]

theorem nongaussian {p a : ℝ} (hmom : Moments CX.noise (core c) p a)
    (ha : a ≠ 0) (u : ℝ) (hv : 0 < v) (m s : ℝ) :
    limitLaw c u v ≠ normal.map (fun x => m+s*x) := by
  have h : Moments (limitLaw c u v) (fun x => x) (v^2*p+u^2*1) (v^3*a+u^3*0) :=
    push_moments ((scale_moments hmom v).prod (scale_moments normal_moments u))
  intro he
  have hm := h.mean
  have ht := h.third
  have hi : Measurable (fun x : ℝ => x) := measurable_id
  rw [he,integral_map (by fun_prop) hi.aestronglyMeasurable,
    integral_add (integrable_const m) (normal_moments.one.const_mul s),
    integral_const_mul,normal_moments.mean,integral_const,measureReal_univ_eq_one,one_smul,
    mul_zero,add_zero] at hm
  subst m
  simp only [zero_add] at he
  rw [he,integral_map (by fun_prop) (hi.pow_const (3:ℕ)).aestronglyMeasurable] at ht
  simp only [mul_pow,integral_const_mul,normal_third,mul_zero,add_zero] at ht
  exact (mul_ne_zero (pow_ne_zero _ hv.ne') ha) ht.symm

end Planar.Z7N
