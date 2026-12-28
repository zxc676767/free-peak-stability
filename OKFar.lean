import OKShapeBest


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {p : ℝ} {F L : ℝ → ℝ}
theorem est_far (hpl : Placed s u γ v f) (hx : v 0 ≤ 1+γ*b) (hs : 0<1+2*s) (hu : 0<u) (hγ : γ∈Icc (0:ℝ) 1)
    (ha : a∈Icc (0:ℝ) 1) (hb : b≤d) (hy' : 0≤d) (hh : 1/2<1+γ*b)
    (h₁ : γ*a≤1/4) (h₂ : -s*(γ*a) ≤ 1/2) (h₃ : Balance s u a b d) :
    FP.dist s f ≤ allowance s u a b d γ * γ := by
  have h : 0<1+γ*b := by linarith only [hh]
  let W := tr u 1 γ b d
  have hg := hγ.1
  have ha' := ha.1
  have hf := hpl.law
  have hM := hpl.peak hs hu hg
  have hp := hf.M_eq.1
  have hj := J1_pos hs
  obtain ⟨hW,h₀⟩ := tr_solid hu hg h hb
  obtain ⟨hq,hq'⟩ := balance_int hs h₃ γ (M f)
  have hv : v ∈ W := by
    unfold W
    rw [mem_tr]
    obtain ⟨⟨h₀,_⟩,h₁,h₁'⟩ := hpl.vertex
    exact ⟨⟨h₀,hx⟩,h₁,by linarith only [h₁',mul_nonneg hg hy']⟩
  obtain ⟨hi,hd⟩ := hpl.cost hs (mul_nonneg hg ha')
    (by linarith only [h₂]) hW hv 0 hq hq'
  have hover := JGTV.overflow_le hf zero_lt_one (mul_nonneg hg ha') h₁ h₂ (tr u 1 γ b d)
  rw [tr_vol hu hg h.le hb] at hover
  have hi₁ := (cost_int hs u a b d).const_mul (M f*γ*FG.J 1 s 0/2)
  have hi₂ := (JGTV.weight_int (adm hs) zero_le_one).integrable.const_mul (M f*γ^2*C₀ u b d)
  have hbound : (∫ y in Ioi 0, bal (q u γ a b d (T s y)) (LB.slice u γ (T s y)) (shell W 0 (T s y+γ*a))*(M f*Real.exp (-y))) ≤
      ∫ y in Ioi 0, (M f*γ*FG.J 1 s 0/2) * (pdf s y*cost u a b d (T s y)) +
        (M f*γ^2*C₀ u b d) * JGTV.weight 2 s 1 y := by
    apply setIntegral_mono_on hi (hi₁.add hi₂) measurableSet_Ioi
    intro y hy
    refine (mul_le_mul_of_nonneg_right (shell_bound hu hγ (T_pos s hy) ha hb h)
      (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    simp only [JGTV.weight,BP.high,pdf]
    field_simp
    ring
  unfold LB.pos JW.pos at hi₁
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,JGTV.weight_mass] at hbound
  refine hd.trans ((add_le_add hover hbound).trans_eq ?_)
  change M f = _ at hM
  rw [hM]
  unfold allowance price
  rw [ν_integral]
  unfold LB.pos JW.pos
  ring

theorem far_local (hs : 0<1+2*s) (hu : 0<u)
    (hb' : -k<b) (ha : a∈Icc (0:ℝ) 1) (hb : b≤0) (hd : 0≤d) (h₃ : Balance s u a b d)
    (hr : (1+2*s)/2 * price s u a b d < r) :
    ∀ᶠ q in around u, ∀ v f, Placed s q.1 q.2 v f → q.2*k ≤ 1-v 0 → scoreA s f < r := by
  obtain ⟨hx,hy⟩ := ordinary_fixV hs hu hd h₃
  rw [← rate_zero hs hu] at hr
  have ht := ((local_contV hs hu a b).tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show factor s u a (botV s a b u) (topV s a b u) 0 < r from
      by rwa [hx,hy]))
  have hc : ContinuousAt (fun q : ℝ×ℝ => 1+q.2*botV s a b q.1) (u,0) := by
    unfold botV rel;fun_prop (disch:=positivity)
  have hb₀ : ContinuousAt (fun q : ℝ×ℝ => botV s a b q.1) (u,0) := by
    unfold botV rel;fun_prop (disch:=positivity)
  filter_upwards [(hb₀.tendsto.mono_left (around_le u)).eventually (eventually_gt_nhds
    (show -k<botV s a b u by rwa [hx])),around_good hu s a,ht,(hc.tendsto.mono_left (around_le u)).eventually
    (eventually_gt_nhds (show (1:ℝ)/2<1+0*botV s a b u by norm_num))] with q hk hq he h
  obtain ⟨hq,hγ,hγ',ha',hb'⟩ := hq
  obtain ⟨h₁,h₂⟩ := ordinary_okV hs hq a b
  intro v f hpl hv
  have hh : botV s a b q.1 ≤ 0 := (min_le_left _ _).trans hb
  have hv' : v 0 ≤ 1+q.2*botV s a b q.1 := by
    linarith only [hv,mul_le_mul_of_nonneg_left hk.le hγ.le]
  exact (to_score hpl hs hq hγ (est_far hpl hv' hs hq ⟨hγ.le,hγ'⟩ ha (hh.trans h₁) h₁ h ha' hb' h₂)).trans_lt he

theorem mixFar (hs : 0<1+2*s) (ha : a∈Icc (0:ℝ) 1)
    (heq : (1-a)*(1-p) = u*a*(1-m))
    (hp : p∈Icc (0:ℝ) 1) (hm : m∈Icc (0:ℝ) 1)
    (ep : (∫ t, |1-p*Z s t| ∂ν s) = F c + c*(1-p))
    (em : (∫ t, |1-m*Z s t| ∂ν s) = F (-c) + (-c)*(1-m)) :
    ∃ b d, -((1+2*s)/2)≤b ∧ b≤0 ∧ 0≤d ∧ Balance s u a b d ∧ price s u a b d = (1-a)*F c + a*(u*F (-c)) := by
  letI := ν_prob hs
  let r := (1+2*s)/2
  have hr : 0<r := by unfold r;positivity
  have hp' := hp.1
  have hm' := hm.1
  have ha' := ha.1
  have ha'' := sub_nonneg.mpr ha.2
  refine ⟨-(a*m*r),(1-a)*p*r,neg_le_neg (mul_le_of_le_one_left hr.le (mul_le_one₀ ha.2 hm.1 hm.2)),neg_nonpos.mpr (by positivity),by positivity,?_,?_⟩
  · have h := Z_mass hs
    unfold Z at h
    rw [integral_const_mul,ν_integral,pdf_T_mass] at h
    unfold Balance lin
    rw [show u * -(a*m*r)+(1-a)*p*r = ((1-a)*p-u*a*m)*r by ring,mul_assoc]
    change r*(FG.J 2 s 0 / FG.J 1 s 0) = 1 at h
    rw [h]
    linarith only [heq]
  have hcost (t : ℝ) : cost u a (-(a*m*r)) ((1-a)*p*r) (T s t) =
      u*a*|1-m*Z s t| + (1-a)*|1-p*Z s t| := by
    rw [cost,show a + -(a*m*r)*T s t = a*(1-m*Z s t) by unfold Z r;ring,
      show 1-(a+(1-a)*p*r*T s t) = (1-a)*(1-p*Z s t) by unfold Z r;ring,
      abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg ha'']
    ring
  have hi (z : ℝ) : Integrable (fun t => |1-z*Z s t|) (ν s) :=
    ((integrable_const _).sub ((Z_int hs).const_mul z)).abs
  unfold price
  simp_rw [hcost]
  rw [integral_add ((hi m).const_mul _) ((hi p).const_mul _),integral_const_mul,
    integral_const_mul,ep,em]
  linarith only [congrArg (· * c) heq]


theorem strictFar (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u*F (-c)<F c) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ -((1+2*s)/2)≤b ∧ b≤0 ∧ 0≤d ∧ Balance s u a b d ∧ price s u a b d < F c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have hw := (cont_at hs hq hc.1).1
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  rcases hc.2.2.2.eq_or_lt with he|hneg
  · have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
    obtain ⟨p,hp',ep⟩ := ordinary hs hf hc.1 hc.2.2.1
    have em := ordinary_one hs hf hc' he
    obtain ⟨b,d,hbk,hb,hd,hbal,heq⟩ := mixFar (u:=u) (a:=1) hs
      (by norm_num) (by ring) hp' (by norm_num) ep em
    exact ⟨1,b,d,by norm_num,hbk,hb,hd,hbal,heq.trans_lt (by simpa using hlt)⟩
  have h₁ : c<1-2*cutoff (ν s) (Z s) := by linarith only [hneg]
  have ht : ∀ᶠ y in 𝓝 c, u*F (-y)<F c :=
    (continuousAt_const.mul hw).eventually (eventually_lt_nhds hlt)
  obtain ⟨y,hy,hy',hi,h₂⟩ :=
    ((show ∀ᶠ y in 𝓝[>] c, c<y from self_mem_nhdsWithin).and
      (((eventually_lt_nhds h₁).and ((show ∀ᶠ y in 𝓝 c, y∈Ioo (-1:ℝ) 1 from
        isOpen_Ioo.mem_nhds hc.1).and ht)).filter_mono nhdsWithin_le_nhds)).exists
  have hi' : -y∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hi.2,by linarith only [hi.1]⟩
  obtain ⟨v,hv,hv'⟩ := split_hi hf hc.1 (Z_meas s) ((Z_pos hs).mono fun _ h => h.le)
    (Z_atomless hs 1) hc.2.2.1
  have hv₀ := zero_lt_one.trans_le hv
  have h₃ : F y < F c := (tangent hf hc.1 hv₀ hv' (Ioo_subset_Icc_self hi) hy.ne').trans_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((div_le_one hv₀).mpr hv)) (sub_nonneg.mpr hy.le)))

  obtain ⟨p,hp',ep⟩ := ordinary hs hf hi (by linarith only [hc.2.2.1,hy])
  obtain ⟨m,hm,em⟩ := ordinary hs hf hi' (by linarith only [hy'])
  obtain ⟨a,ha,heq⟩ := pick_weight hu hp'.2 hm.2
  obtain ⟨b,d,hbk,hb,hd,hbal,he⟩ := mixFar hs ha heq hp' hm ep em
  refine ⟨a,b,d,ha,hbk,hb,hd,hbal,he.trans_lt ?_⟩
  rcases ha.2.eq_or_lt with rfl|h
  · simpa using h₂
  linarith only [mul_lt_mul_of_pos_left h₃ (sub_pos.mpr h),mul_le_mul_of_nonneg_left h₂.le ha.1]


end Planar.OK
