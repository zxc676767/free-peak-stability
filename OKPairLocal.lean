import OKPairEst
import OKPairFit


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {X Y Z R D H P Q A B L : ℝ}
variable {w : ℝ} {F L : ℝ → ℝ} {ι : Type*} {l : Filter ι} {U Γ : ι → ℝ} {W : ι → E} {G : ι → E → ℝ}
theorem p_zero (hs : 0<1+2*s) (hu : 0<u) (a w b d e : ℝ) :
    pallow s u a w b d e 0*(2*V₀ u+(1+2*s)*0) = (1+2*s)/2 * pprice s u a w b d e := by
  have hj : FG.J 2 s 0 = (2/(1+2*s))*FG.J 1 s 0 := by
    have h := FG.J_next (n:=1) (s:=s) (adm hs)
    norm_num at h
    rw [h]
    ring
  have hv := vol_pos hu
  have h₁ := J1pos hs
  simp [pallow,LB.mass,hj]
  field_simp
  ring

theorem pair_local (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hi : u∈interval F L c) (hk : 0<k) :
    ∃ r, r<sharp s F L c ∧ ∀ᶠ q in around u,
      ∀ v f, Placed s q.1 q.2 v f → v 0≤1/2 → q.2*k≤v 0 → scoreA s f<r := by
  have hu' : 1<u := interval_gt hs hq hp hi
  have hu := zero_lt_one.trans hu'
  obtain ⟨a,w,b,d,e,ha,hw,hz,hb,hd,he,hk',hbal,hlt⟩ := pair_fit hs hq hp hi hk
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt (show 0<(1+2*s)/2 by positivity))
  refine ⟨r,by rw [sharp,(at_peak hs (left hs) hq hp).2.1];exact hr',?_⟩
  rw [← p_zero hs hu] at hr
  let B := fun q : ℝ×ℝ => pbot s q.1 a w d e
  have hB : Tendsto B (around u) (𝓝 b) := by
    rw [← (pbot_iff hs hu).mpr hbal]
    exact (show ContinuousAt B (u,0) from by unfold B pbot lin;fun_prop (disch:=positivity)).tendsto.mono_left (around_le u)
  have h₁ : Tendsto Prod.fst (around u) (𝓝 u) := tendsto_fst
  have h₂ : Tendsto Prod.snd (around u) (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hm : Tendsto (fun q : ℝ×ℝ => (1:ℝ)/LB.mass s q.1 q.2) (around u) (𝓝 (1/LB.mass s u 0)) :=
    tendsto_const_nhds.div ((show Continuous (fun q : ℝ×ℝ => LB.mass s q.1 q.2) from
      by unfold LB.mass V₀;fun_prop).continuousAt.tendsto.mono_left (around_le u))
        (mass_pos hs hu le_rfl).ne'
  have ht := pprice_path hs h₁ (tendsto_const_nhds (x:=a)) (tendsto_const_nhds (x:=w))
    hB (tendsto_const_nhds (x:=d)) (tendsto_const_nhds (x:=e))
  have hc : Tendsto (fun q : ℝ×ℝ => pallow s q.1 a w (B q) d e q.2*(2*V₀ q.1+(1+2*s)*q.2))
    (around u) (𝓝 (pallow s u a w b d e 0*(2*V₀ u+(1+2*s)*0))) := by
    let R := fun z : ℝ×ℝ×ℝ×ℝ×ℝ =>
      let u := z.1
      let γ := z.2.1
      let b := z.2.2.1
      z.2.2.2.1 * (4*(V₀ u + γ*(lin u b d-e) + γ^2*(rem u b d-rem u e d))*γ^2*(a+w)^3 +
        (FG.J 1 s 0/2 * z.2.2.2.2 + γ*PC u b d e * JGTV.mass 2 s 1))*(2*V₀ u+(1+2*s)*γ)
    have hr : Continuous R := by unfold R;dsimp only;unfold V₀ lin rem PC pk;fun_prop
    exact (hr.tendsto _).comp (h₁.prodMk_nhds (h₂.prodMk_nhds (hB.prodMk_nhds (hm.prodMk_nhds ht))))
  filter_upwards [around_good hu s (a+w),hc.eventually (eventually_lt_nhds hr),
    h₁.eventually_const_lt hu',hB.eventually (eventually_lt_nhds hb),
    ((h₁.mul_const w).const_add a).eventually (eventually_lt_nhds hz),
    ((h₂.mul (hB.sub_const e)).const_add 1).eventually_const_lt (show 0<1+0*(b-e) by norm_num),
    (((hB.mul h₂).mul_const (a+w)).const_add a).eventually_const_lt (show 0<a+b*0*(a+w) by simpa),
    ((h₂.mul hB).const_add 1).eventually_const_lt (show (1:ℝ)/2<1+0*b by norm_num)]
    with q hq hr h₁ hb hz hl hr₀ hh
  intro v f hpl hx hx₀
  obtain ⟨hu,hg,hg',ha',hb'⟩ := hq
  refine (to_score hpl hs hu hg (pestimate hpl ((mul_le_mul_of_nonneg_left hk'.le hg.le).trans hx₀)
    hx hs h₁.le ⟨hg.le,hg'⟩ ha.le hw hz.le hb.le hd he hl hr₀.le hh ha' hb'
      ((pbot_iff hs hu).mp rfl))).trans_lt hr


theorem pair_uniform (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) (hk : 0<k) :
    ∀ᶠ q in (𝓝ˢ (interval F L c)) ×ˢ ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 (sharp s F L c)),
      ∀ v f, Placed s q.1 (chooseγ s q.1 q.2.1) v f → v 0≤1/2 → scoreA s f=q.2.2 →
        v 0<chooseγ s q.1 q.2.1*k := by
  refine (show IsCompact (interval F L c) from isCompact_Icc).mem_nhdsSet_prod_of_forall ?_
  intro u hu
  obtain ⟨r,hr,hh⟩ := pair_local hs hq hp hu hk
  have hu' : 1<u := interval_gt hs hq hp hu
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp
    ((choose_joint hs (zero_lt_one.trans hu')).eventually hh)
  refine eventually_prod_iff.mpr ⟨P,hP,fun q => Q q.1 ∧ r<q.2,?_,?_⟩
  · exact eventually_prod_iff.mpr ⟨Q,hQ,(r<·),eventually_gt_nhds hr,fun {_} hx {_} hy => ⟨hx,hy⟩⟩
  intro x h₁ q h₂ v f hpl hv he
  exact lt_of_not_ge fun hn => (not_lt.mpr h₂.2.le) (he.symm.trans_lt (h h₁ h₂.1 _ _ hpl hv hn))

/-- Joint saturation for every sequence of normalized trapezoidal layers,
including the case of a one-point admissible aspect interval. -/
theorem trapezoid_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (h : ∀ᶠ i in l, 1≤U i ∧ 0≤Γ i ∧ Placed s (U i) (Γ i) (W i) (G i))
    (he : Tendsto (fun i => V.errorV s (G i)) l (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c)) ↔
      Tendsto U l (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) ∧
      Tendsto (fun i => W i 0/Real.sqrt (V.errorV s (G i))) l (𝓝 0) := by
  constructor
  · intro ht
    obtain ⟨hu,hw⟩ := long_necessary hs hq hp h he ht
    refine ⟨hu,tendsto_order.2 ⟨?_,?_⟩⟩
    · intro r hr
      exact h.mono fun _ hi => hr.trans_le (div_nonneg hi.2.2.vertex.1.1 (Real.sqrt_nonneg _))
    intro r hr
    let B := L (-c)/F c+1
    have h₁ : 1<aspect F L c := interval_gt hs hq hp (interval_left hs hq hp)
    have hB : 0<B := by unfold B;linarith only [h₁,(interval_left hs hq hp).2]
    have hb : ∀ᶠ i in l, U i<B :=
      hu.eventually (isOpen_Iio.mem_nhdsSet.mpr (show interval F L c⊆Iio B from
        fun _ hy => hy.2.trans_lt (lt_add_one _)))
    have hk : 0<r/(4*B) := by positivity
    have hh := (hu.prodMk (he.prodMk ht)).eventually (pair_uniform hs hq hp hk)
    filter_upwards [h,he.eventually self_mem_nhdsWithin,he.eventually (adjust_small s),
      hb,hw,hh] with i h hx ha hb hw hh
    obtain ⟨hu,hγ,hpl⟩ := h
    have hu' := zero_lt_one.trans_le hu
    have hz := Real.sqrt_pos.mpr (show 0<V.errorV s (G i) from hx)
    have hpi := hpl
    rw [← hpl.identify hs hu' hγ] at hpi
    have hl := hh _ _ hpi hw rfl
    rw [div_lt_iff₀ hz]
    apply hl.trans_le
    have hv : V₀ (U i) ≤ B := le_trans (b:=U i) (by unfold V₀;linarith only [hu]) hb.le
    unfold chooseγ
    have hh₀ := mul_le_mul_of_nonneg_left ha (vol_pos hu').le
    refine (mul_le_mul_of_nonneg_right (hh₀.trans (mul_le_mul_of_nonneg_right hv
      (show 0≤4*Real.sqrt (V.errorV s (G i)) by positivity))) hk.le).trans_eq ?_
    field_simp
    ring
  rintro ⟨hu,hw⟩
  exact vertex_sufficient hs hq hp h he hu hw

end Planar.OK
