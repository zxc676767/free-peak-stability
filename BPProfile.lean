import BPPeak
import BPSumLaw

/-! The scaled volume radius, normalized lifted density and its pushforward identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open ND Dimension
variable {f : Space n → ℝ}

def radius (s : ℝ) (f : Space n → ℝ) (t : ℝ) :=
  (M f * volume.real (K s f t)) ^ (1/(n:ℝ))

def pR (n : ℕ) (s : ℝ) (R : ℝ → ℝ) (y : ℝ) :=
  Real.exp (-y) * R (T s y)^n

theorem radius_profile (hf : Law s f) (hn : 0 < n) :
    (∀ t ∈ interval s, 0 < radius s f t) ∧ MonotoneOn (radius s f) (interval s) ∧
    ConcaveOn ℝ (interval s) (radius s f) := by
  have e : radius s f =
      (fun y => (M f)^(1/(n:ℝ)) * rad f y) ∘ time s := by
    ext t
    rw [radius,K,Real.mul_rpow hf.M_eq.1.le measureReal_nonneg]
    rfl
  rw [e]
  exact PR.from_arc ((rad_arc hf hn).mul (Real.rpow_pos_of_pos hf.M_eq.1 _))

theorem radius_power (hf : Law s f) (hn : 0 < n) (t : ℝ) :
    radius s f t ^ n = M f * volume.real (K s f t) :=
  rroot (mul_nonneg hf.M_eq.1.le measureReal_nonneg) hn

theorem pR_eq (hf : Law s f) (hn : 0 < n) (y : ℝ) :
    pR n s (radius s f) y = p (sampling f) (information f) y := by
  rw [pR,radius_power hf hn,K_T,p,tilt_info hf]

theorem pR_mass (hf : Law s f) (hn : 0 < n) :
    IntegrableOn (pR n s (radius s f)) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), pR n s (radius s f) y) = 1 := by
  letI := hf.sampling_prob
  rw [funext (pR_eq hf hn)]
  refine ⟨(p_int _ (info_meas hf)).integrableOn,?_⟩
  rw [← integral_Ici_eq_integral_Ioi,← p_mass (sampling f) (info_meas hf)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    p_zero (info_nn hf) (lt_of_not_ge hy)

theorem pR_density (hf : Law s f) (hn : 0 < n) :
    ((sampling f).prod noise).map (Z (information f)) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun y =>
        ENNReal.ofReal (pR n s (radius s f) y)) := by
  letI := hf.sampling_prob
  rw [Z_density _ (info_meas hf),funext (pR_eq hf hn)]
  ext A hA
  rw [withDensity_apply _ hA,withDensity_apply _ hA,Measure.restrict_restrict hA,
    ← lintegral_indicator hA,← lintegral_indicator (hA.inter measurableSet_Ioi)]
  apply lintegral_congr_ae
  filter_upwards [ae_ne_real 0] with y hy
  rcases lt_or_gt_of_ne hy with h|h
  · simp [indicator,p_zero (info_nn hf) h,not_lt.mpr h.le]
  · by_cases ha : y ∈ A
    · rw [indicator_of_mem ha,indicator_of_mem (show y ∈ A ∩ Ioi 0 from ⟨ha,h⟩)]
    · rw [indicator_of_not_mem ha,
        indicator_of_not_mem (show y ∉ A ∩ Ioi 0 from fun hh => ha hh.1)]

theorem pR_mass_eq (n : ℕ) (s : ℝ) (F : ℝ → ℝ) :
    (∫ y in Ioi (0:ℝ), pR n s F y) = moment n (F ∘ T s) 0 := by
  simp only [moment,pR,pow_zero,mul_one,Function.comp_apply]

theorem pR_congr (n : ℕ) (he : EqOn F G (interval s)) :
    (volume.restrict (Ioi (0:ℝ))).withDensity (fun y => ENNReal.ofReal (pR n s F y)) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun y => ENNReal.ofReal (pR n s G y)) := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  rw [pR,pR,he (PR.time_mem s hy)]

theorem lifted_stats (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    let ν := (sampling f).prod noise
    let W := Z (information f)
    (∫ z, W z ∂ν) = BL.mean f + 1 ∧
    (∫ z, (W z - (BL.mean f + 1))^2 ∂ν) = BL.variance f + 1 := by
  letI := hf.sampling_prob
  obtain ⟨hi,hj,_⟩ := hf.moments hn hs
  have hv := BL.lift_variance hi hj
  rw [Z_mean hi] at hv
  exact ⟨Z_mean hi,hv⟩

/-- The realization theorem with an essential peak, all ball levels
and the density identity for the prescribed radius. -/
theorem realize_pR (hn : 0 < n) (hm : 0 < m)
    (hp : ∀ t ∈ interval s, 0 < F t) (hF : MonotoneOn F (interval s))
    (hC : ConcaveOn ℝ (interval s) F) (h0 : (∫ y in Ioi (0:ℝ), pR n s F y) = 1) :
    ∃ (f : Space n → ℝ) (c : ℝ), 0 < c ∧ Law s f ∧ M f = m ∧ essSup f volume = m ∧
      f 0 = m ∧ EqOn (radius s f) F (interval s) ∧
      (∀ t ∈ interval s, K s f t = Metric.closedBall 0 (c * F t)) ∧
      {w | f w = m} = (⋂ t ∈ interval s, Metric.closedBall 0 (c * F t)) ∧
      ((sampling f).prod noise).map (Z (information f)) =
        (volume.restrict (Ioi (0:ℝ))).withDensity (fun y => ENNReal.ofReal (pR n s F y)) := by
  obtain ⟨f,c,hc,hf,hM,hf₀,hK⟩ := PR.profile_converse hn hm hp hF hC h0
  have hk (t : ℝ) (ht : t ∈ interval s) : K s f t = Metric.closedBall 0 (c * F t) ∧
      M f * volume.real (K s f t) = F t^n := hK t ht
  have he : EqOn (radius s f) F (interval s) := by
    intro t ht
    rw [radius,(hk t ht).2,one_div,Real.pow_rpow_inv_natCast (hp t ht).le hn.ne']
  refine ⟨f,c,hc,hf,hM,(peak_essential hf).trans hM,hf₀,he,fun t ht => (hk t ht).1,?_,
    (pR_density hf hn).trans (pR_congr n he)⟩
  rw [← hM,mode_intersection hf]
  ext w
  rw [mem_iInter₂,mem_iInter₂]
  exact forall_congr' fun t => forall_congr' fun ht => by rw [(hk t ht).1]

end Planar.BP

