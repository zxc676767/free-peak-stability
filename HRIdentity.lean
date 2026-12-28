import HRBase
import BLRealize

/-! The Rényi gap for q different from one, and the Shannon identity
at one. The vanishing values of the density contribute zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

theorem gap_Y (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) (hne : q ≠ 1) :
    gap f q = Real.log (momentY f q) / (1-q) := by
  have he := sub_ne_zero.mpr hne.symm
  rw [gap,if_neg hne,Y_eq_power h (max_lt_iff.mp hq).1,
    Real.log_mul (Real.rpow_pos_of_pos h.M_eq.1 _).ne' (power_pos h hn hs hq).ne',
    Real.log_rpow h.M_eq.1]
  field_simp
  ring

theorem gap_Z (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) (hne : q ≠ 1) :
    gap f q = Real.log (q*momentZ f q) / (1-q) := by
  have hp := (max_lt_iff.mp hq).1
  rw [Z_eq_Y h hp,mul_div_cancel₀ _ hp.ne',gap_Y h hn hs hq hne]

theorem at_one (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    momentY f 1 = 1 ∧ momentZ f 1 = 1 ∧
    Integrable (fun x => f x * Real.log (f x)) ∧
    -(∫ x, f x * Real.log (f x)) + Real.log (M f) = mean f := by
  have h₁ : momentY f 1 = 1 := by
    letI := h.sampling_prob
    simp [momentY]
  have hi := (h.moments hn hs).1
  rw [sampling,integrable_withDensity_iff_integrable_smul' h.usc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp_rw [ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul] at hi
  have he : (fun x => f x * Real.log (f x)) =
      (fun x => f x * Real.log (M f) - f x * information f x) := by
    ext x
    rcases (h.nonneg x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul,zero_mul,zero_mul,sub_zero]
    rw [information,Real.log_div h.M_eq.1.ne' hx.ne']
    ring
  have hi' := h.integrable.mul_const (Real.log (M f))
  refine ⟨h₁,by rw [Z_eq_Y h zero_lt_one,h₁,div_one],by rw [he]; exact hi'.sub hi,?_⟩
  rw [he,integral_sub hi' hi,integral_mul_const,h.mass,one_mul,mean,
    sampling,integral_withDensity_eq_integral_toReal_smul h.usc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul]
  ring

theorem gap_one (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : gap f 1 = mean f := by
  rw [gap,if_pos rfl]
  exact (at_one h hn hs).2.2.2

theorem profile_int {F : ℝ → ℝ} (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) (h : Arc s F) :
    IntegrableOn (fun t => Real.exp (-q*t)*(F t)^n) (Ioi (0:ℝ)) := by
  obtain ⟨f,hf,_,hF,_,_⟩ := BL.realize hn hs zero_lt_one h
  letI := hf.sampling_prob
  have hh := (weighted_iff (info_meas hf) (φ:=fun t => Real.exp ((1-q)*t))
    (by fun_prop)).mpr (intZ hf hn hs hq)
  have hp := BP.mass_pos h hs
  refine (hh.mul_const (BP.moment n F 0)).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  simp only [p,tilt_info hf,hF t ht]
  rw [show -q*t = -t+(1-q)*t by ring,Real.exp_add]
  field_simp
  ring

theorem envelope_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : max 0 (-(n:ℝ)*s) < q) :
    IntegrableOn (fun t => Real.exp (-q*t)*(1+Ref.T s t)^n) (Ioi (0:ℝ)) := by
  simpa only [BP.high,add_comm _ (1:ℝ)] using
    profile_int hn hs hq (BP.high_arc s zero_le_one)

end Planar.HR
