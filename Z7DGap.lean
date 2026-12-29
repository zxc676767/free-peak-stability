import Z7DTail

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7D
open QP JH QC
variable {n : ℕ} {a b t L : ℝ}


def c := TG.G 1 / TG.K / 8
theorem c_pos : 0 < c := div_pos (div_pos (TG.G_pos _) TG.K_pos) (by norm_num)

theorem normal_gap (hb : b ∈ Ioo (0:ℝ) 1) :
    4*c*(1-b) ≤ Phi 1 - Phi (Real.sqrt b) := by
  have hs : Real.sqrt b ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hb.2.le
  have hv : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have ht : (1-b)/2 ≤ 1-Real.sqrt b := by
    nlinarith only [Real.sq_sqrt hb.1.le,sq_nonneg (1-Real.sqrt b)]
  obtain ⟨z,hz,he⟩ := TZ.mvt hs (fun x _ => TG.H_deriv x)
  have hg := TG.G_antitone (show z ∈ Ici 0 from hv.trans hz.1)
    (show (1:ℝ) ∈ Ici 0 from (zero_le_one : (0:ℝ) ≤ 1)) hz.2
  rw [Phi,Phi,← sub_div,he,le_div_iff₀ TG.K_pos]
  have h₀ := mul_le_mul hg ht (by linarith only [hb.2]) (TG.G_pos _).le
  rw [show 4*c*(1-b)*TG.K = TG.G 1*((1-b)/2) by
    unfold c;field_simp [TG.K_pos.ne'];ring]
  exact h₀

theorem weighted_cdf (hn : 0 < n) (ha : 0 < JH.cut n t)
    (hb : 0 < b) (he : wn n t = b) :
    (stdLaw (below n t) (pdf n t)).real (Iic 1) * JH.F n (JH.cut n t) ≤
        JH.F n (JH.cut n (Real.sqrt b)) := by
  letI := below_prob hn ha
  let A := (std (below n t) (pdf n t)) ⁻¹' Iic (1:ℝ)
  let B := {x | U n x ≤ Real.sqrt b}
  have hm : MeasurableSet B := measurableSet_le (U_meas n) measurable_const
  have hab : A ≤ᵐ[below n t] B := by
    filter_upwards [below_std hn ha hb he] with x hx
    intro hx'
    change std (below n t) (pdf n t) x ≤ 1 at hx'
    change U n x ≤ Real.sqrt b
    rw [hx,conditioned_mean hn ha,div_le_iff₀ (Real.sqrt_pos.mpr hb)] at hx'
    linarith only [hx',drop_pos hn ha]
  rw [stdLaw,map_measureReal_apply (below_spec hn ha).std_meas measurableSet_Iic]
  refine (mul_le_mul_of_nonneg_right (show (below n t).real A ≤ (below n t).real B from
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hab))
    (below_mass hn ha).le).trans ?_
  rw [below,Measure.real,Measure.smul_apply,Measure.restrict_apply hm,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,← Measure.real,← Measure.real,← JH.F,
    inv_mul_eq_div,div_mul_cancel₀ _ (below_mass hn ha).ne']
  change _ ≤ JH.F n ((n:ℝ)+Real.sqrt n * Real.sqrt b)
  rw [← U_cdf hn]
  exact measureReal_mono inter_subset_left

theorem lower_example (hn : 0 < n) (ha : 0 < JH.cut n t) (ht : 0 ≤ t)
    (hb : b ∈ Ioo (0:ℝ) 1) (he : wn n t = b) (hc : 1 ≤ c*t^2) :
    ∃ f : Dimension.Space n → ℝ, ND.Law 0 f ∧
      BL.variance f = b*n ∧ 3*c*(1-b) ≤ kol f + QG.constant / Real.sqrt n := by
  letI := below_prob hn ha
  obtain ⟨f,hf,_,hv,_,hcdf,_⟩ := JM.transfer (below_spec hn ha)
  have hv' := below_variance hn ha
  rw [hv,he] at hv'
  refine ⟨f,hf,hv',?_⟩
  have hF : JH.F n (JH.cut n t) ≤ 1 := measureReal_le_one
  have hk := weighted_cdf hn ha hb.1 he
  rw [hcdf] at hk
  have hj := tail_bound hn ht
  rw [he] at hj
  have hi : 1 - JH.F n (JH.cut n t) ≤ c*(1-b) := by
    have hi' := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hF)
    rw [one_mul,mul_assoc] at hi'
    exact hi'.trans (mul_le_mul_of_nonneg_left hj c_pos.le)
  have hig := (le_abs_self _).trans (F_error hn (Real.sqrt b))
  change JH.F n (JH.cut n (Real.sqrt b)) - Phi (Real.sqrt b) ≤ _ at hig
  have hh := (neg_le_abs _).trans (kol_ge hf 1)
  have h1 := mul_le_mul_of_nonneg_right (cdf_bounds hf 1).2 (sub_nonneg.mpr hF)
  linarith only [hh,h1,hig,hi,hk,normal_gap hb]


/-- Exact calibration above a specified positive cutoff. -/
theorem calibrate (hn : 0 < n) (hL : 1 ≤ L) (hb : b ∈ Ioo (0:ℝ) 1)
    (hp : wn n L < b) : ∃ t, L ≤ t ∧ wn n t = b := by
  obtain ⟨m,hm,hq⟩ := QF.factor hb
  let r := max m L
  have hr : L ≤ r := le_max_right _ _
  have hr' : m ≤ r := le_max_left _ _
  have hrm := hm.trans hr'
  have hmr : 27 ≤ (1-b)*r^2 := hq.trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hm) hr' _) (sub_nonneg.mpr hb.2.le)
  have hw : b ≤ wn n r := by
    rw [wn,JH.cut,mul_comm (Real.sqrt _),le_div_iff₀ (by positivity : 0 < (n:ℝ))]
    exact QF.upper_variance hn hrm hmr
  have hi : Icc L r ⊆ Ioi (-Real.sqrt n) := fun t h =>
    lt_of_lt_of_le (show -Real.sqrt n < L by linarith [Real.sqrt_nonneg (n:ℝ)]) h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hr ((wn_cont hn).mono hi)
    (show b ∈ Icc _ _ from ⟨hp.le,hw⟩)
  exact ⟨t,ht.1,he⟩

theorem large_floor : ∃ L : ℝ, 1 ≤ L ∧ 1 ≤ c*L^2 := by
  have h : Tendsto (fun t : ℝ => c*t^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop c_pos
  exact ((eventually_ge_atTop (1:ℝ)).and (h.eventually (eventually_ge_atTop 1))).exists

/-- In every sufficiently large dimension all sufficiently small prescribed
relative deficits are realized. The constants and the dimension threshold
are independent of the deficit. -/
theorem uniform_deficit :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ d ∈ Ioo (0:ℝ) d₀, ∃ f : Dimension.Space n → ℝ,
        ND.Law 0 f ∧ BL.variance f = (1-d)*n ∧
        3*c*d ≤ QC.kol f + QG.constant / Real.sqrt n := by
  obtain ⟨L,hL,hc⟩ := large_floor
  have hL' := zero_lt_one.trans_le hL
  have hw : JH.w L < 1 := by
    have h₀ : 0 < JH.h L := div_pos (TG.G_pos _) (H_pos _)
    exact sub_lt_self _ (mul_pos (add_pos hL' h₀) h₀)
  let d₀ := min 1 ((1-JH.w L)/2)
  have hd₀ : 0 < d₀ := lt_min zero_lt_one (half_pos (sub_pos.mpr hw))
  have hd₁ : d₀ ≤ 1 := min_le_left _ _
  have ht : JH.w L < 1-d₀ := by
    linarith only [hw,show d₀ ≤ (1-JH.w L)/2 from min_le_right _ _]
  refine ⟨d₀,hd₀,hd₁,?_⟩
  filter_upwards [eventually_gt_atTop 0,(wn_limit L).eventually (gt_mem_nhds ht)] with n hn hp
  intro d hd
  have hb : 1-d ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr (hd.2.trans_le hd₁),sub_lt_self _ hd.1⟩
  obtain ⟨t,htL,he⟩ := calibrate hn hL hb (hp.trans (sub_lt_sub_left hd.2 1))
  have ht' := hL'.trans_le htL
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL'.le htL 2) c_pos.le)
  simpa only [sub_sub_cancel] using lower_example hn
    (show 0 < JH.cut n t by unfold JH.cut;positivity) ht'.le hb he hc'

/-- In particular the linear correction cannot be replaced by a smaller
order term uniformly when the CLT term is negligible. -/
theorem prescribed_deficit :
    ∃ c₀ d₀ : ℝ, 0 < c₀ ∧ 0 < d₀ ∧ d₀ ≤ 1 ∧
      ∀ d ∈ Ioo (0:ℝ) d₀, ∀ᶠ n : ℕ in atTop, ∃ f : Dimension.Space n → ℝ,
        ND.Law 0 f ∧ BL.variance f = (1-d)*n ∧ c₀*d ≤ QC.kol f := by
  obtain ⟨d₀,hd₀,hd₁,hh⟩ := uniform_deficit
  refine ⟨c,d₀,c_pos,hd₀,hd₁,?_⟩
  intro d hd
  have he := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop QG.constant
  have hc := mul_pos c_pos hd.1
  filter_upwards [hh,he.eventually (gt_mem_nhds hc)] with n hn h
  obtain ⟨f,hf,hv,hk⟩ := hn d hd
  refine ⟨f,hf,hv,?_⟩
  change QG.constant / Real.sqrt n < c*d at h
  linarith only [hk,h,hc]

end Planar.Z7D
