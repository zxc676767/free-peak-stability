import OKOrdV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

attribute [local instance] LB.unit_prob
variable {p : ℝ} {F L : ℝ → ℝ}
def botV (s a b u : ℝ) := min b (rel s a u / u)
def topV (s a b u : ℝ) := rel s a u-u*botV s a b u
theorem ordinary_fixV (hs : 0<1+2*s) (hu : 0<u) (hb : 0≤d) (h : Balance s u a b d) :
    botV s a b u = b ∧ topV s a b u = d := by
  have he : rel s a u = u*b+d := by
    rw [rel,div_eq_iff (div_pos (J2_pos hs) (J1_pos hs)).ne']
    unfold Balance lin at h
    linarith only [h]
  have h₁ : botV s a b u=b := min_eq_left ((le_div_iff₀ (by positivity : 0<u)).mpr
    (by rw [he];linarith only [hb]))
  exact ⟨h₁,by rw [topV,h₁,he];ring⟩

theorem ordinary_okV (hs : 0<1+2*s) (hu : 0<u) (a b : ℝ) :
    0≤topV s a b u ∧ Balance s u a (botV s a b u) (topV s a b u) := by
  have h : botV s a b u≤rel s a u/u := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0<u)] at h
  unfold Balance lin topV
  exact ⟨by linarith only [h],by linarith only [rel_mul hs u a]⟩

theorem local_contV (hs : 0<1+2*s) (hu : 0<u) (a b : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => factor s q.1 a (botV s a b q.1) (topV s a b q.1) q.2) (u,0) := by
  have hb : ContinuousAt (fun q : ℝ×ℝ => botV s a b q.1) (u,0) := by
    unfold botV rel;fun_prop (disch:=positivity)
  have hd : ContinuousAt (fun q : ℝ×ℝ => topV s a b q.1) (u,0) := by
    unfold topV rel;exact ContinuousAt.sub (by fun_prop) (continuousAt_fst.mul hb)
  have hp : ContinuousAt (fun q : ℝ×ℝ => price s q.1 a (botV s a b q.1) (topV s a b q.1))
      (u,0) := by
    letI := ν_prob hs
    simp_rw [price_affine hs]
    have hc := affine_cont (T_int hs)
    exact (continuousAt_fst.mul (hc.continuousAt.comp
      (continuousAt_const.prodMk_nhds hb))).add
      (hc.continuousAt.comp (continuousAt_const.prodMk_nhds hd.neg))
  have hm : ContinuousAt (fun q : ℝ×ℝ => (1:ℝ)/LB.mass s q.1 q.2) (u,0) :=
    continuousAt_const.div (by unfold LB.mass V₀;fun_prop)
      (mass_pos hs hu le_rfl).ne'
  unfold factor allowance V₀ lin rem C₀ κ
  fun_prop (disch:=positivity)

theorem upper_localV (hs : 0<1+2*s) (hu : 0<u)
    (ha : a∈Icc (0:ℝ) 1) (hb : b≤0) (hd : 0≤d) (h₃ : Balance s u a b d)
    (hr : (1+2*s)/2 * price s u a b d < r) :
    ∀ᶠ q in around u, ∀ v f, Placed s q.1 q.2 v f → v 0 ≤ 1/2 → scoreA s f < r := by
  obtain ⟨hx,hy⟩ := ordinary_fixV hs hu hd h₃
  rw [← rate_zero hs hu] at hr
  have ht := ((local_contV hs hu a b).tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show factor s u a (botV s a b u) (topV s a b u) 0 < r from
      by rwa [hx,hy]))
  have hc : ContinuousAt (fun q : ℝ×ℝ => 1+q.2*botV s a b q.1) (u,0) := by
    unfold botV rel;fun_prop (disch:=positivity)
  filter_upwards [around_good hu s a,ht,(hc.tendsto.mono_left (around_le u)).eventually
    (eventually_gt_nhds (show (1:ℝ)/2<1+0*botV s a b u by norm_num))] with q hq he h
  obtain ⟨hq,hγ,hγ',ha',hb'⟩ := hq
  obtain ⟨h₁,h₂⟩ := ordinary_okV hs hq a b
  intro v f hpl hv
  have hh : botV s a b q.1 ≤ 0 := (min_le_left _ _).trans hb
  exact (to_score hpl hs hq hγ (estV hpl hv hs hq ⟨hγ.le,hγ'⟩ ha (hh.trans h₁) h₁ h ha' hb' h₂)).trans_lt he

theorem mixV (hs : 0<1+2*s) (ha : a∈Icc (0:ℝ) 1)
    (heq : (1-a)*(1-p) = u*a*(1-m))
    (hp : p∈Icc (0:ℝ) 1) (hm : m∈Icc (0:ℝ) 1)
    (ep : (∫ t, |1-p*Z s t| ∂ν s) = F c + c*(1-p))
    (em : (∫ t, |1-m*Z s t| ∂ν s) = F (-c) + (-c)*(1-m)) :
    ∃ b d, b≤0 ∧ 0≤d ∧ Balance s u a b d ∧ price s u a b d = (1-a)*F c + a*(u*F (-c)) := by
  letI := ν_prob hs
  let r := (1+2*s)/2
  have hr : 0<r := by unfold r;positivity
  have hp' := hp.1
  have hm' := hm.1
  have ha' := ha.1
  have ha'' := sub_nonneg.mpr ha.2
  refine ⟨-(a*m*r),(1-a)*p*r,neg_nonpos.mpr (by positivity),by positivity,?_,?_⟩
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


end Planar.OK
