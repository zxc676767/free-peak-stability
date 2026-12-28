import OKPairPrice


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {X Y Z R D H P Q A B L : ℝ}
variable {w : ℝ} {F L : ℝ → ℝ}

theorem pprice_path (hs : 0<1+2*s) {ι : Type*} {l : Filter ι}
    {U A W B D E : ι → ℝ} (hu : Tendsto U l (𝓝 u)) (ha : Tendsto A l (𝓝 a))
    (hw : Tendsto W l (𝓝 w)) (hb : Tendsto B l (𝓝 b)) (hd : Tendsto D l (𝓝 d))
    (he : Tendsto E l (𝓝 e)) :
    Tendsto (fun i => pprice s (U i) (A i) (W i) (B i) (D i) (E i)) l
      (𝓝 (pprice s u a w b d e)) := by
  simp_rw [pcost_cont hs]
  letI := ν_prob hs
  have h := affine_cont (T_int hs)
  exact ((hu.mul ((h.tendsto _).comp (ha.prodMk_nhds hb))).add
    ((h.tendsto _).comp ((tendsto_const_nhds.sub (ha.add (hu.mul hw))).prodMk_nhds hd.neg))).add
    ((h.tendsto _).comp (hw.neg.prodMk_nhds he))

def PairFit (s u r k : ℝ) := ∃ a w b d e : ℝ, 0<a ∧ 0≤w ∧ a+u*w<1 ∧
    b<0 ∧ 0≤d ∧ 0≤e ∧ e<k ∧ PBal s u a w b d e ∧ pprice s u a w b d e<r

theorem pair_interior (hs : 0<1+2*s) (hu : 0<u)
    (ha : 0≤a) (hw : 0≤w) (hz : a+u*w≤1) (hb : b≤0) (hd : 0≤d) (he : 0≤e) (hk : e<k)
    (hbal : PBal s u a w b d e) (hr : pprice s u a w b d e<r) :
    PairFit s u r k := by
  let A := 1/(2*(u+1))
  let D := u+1/(2*(FG.J 2 s 0/FG.J 1 s 0))
  have hj := J1pos hs
  have hj' := J2_pos hs
  have hA : 0<A := by unfold A;positivity
  have hD : 0<D := by unfold D;positivity
  have hA' : A<1 := (div_lt_one (by positivity : 0<2*(u+1))).mpr (by linarith)
  have hB : PBal s u A 0 (-1) D 0 := by
    unfold PBal lin A D
    field_simp
    ring
  have ht (x y : ℝ) : Tendsto (fun t => (1-t)*x+t*y) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => (1-t)*x+t*y) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have hm := pprice_path hs (tendsto_const_nhds (x:=u)) (ht a A) (ht w 0) (ht b (-1)) (ht d D) (ht e 0)
  obtain ⟨t,ht₀,ht₁,hr'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds zero_lt_one |>.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
    (hm.eventually (eventually_lt_nhds hr)))).exists
  have hp := sub_pos.mpr ht₁
  refine ⟨_,_,_,_,_,by positivity,by positivity,?_,?_,by positivity,by positivity,?_,?_,hr'⟩
  · linarith only [mul_le_mul_of_nonneg_left hz hp.le,mul_lt_mul_of_pos_left hA' ht₀]
  · linarith only [ht₀,mul_nonpos_of_nonneg_of_nonpos hp.le hb]
  · linarith only [hk,mul_nonneg ht₀.le he]
  unfold PBal lin at hbal hB ⊢
  linear_combination (1-t)*hbal+t*hB

theorem pair_fit (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hi : u∈interval F L c) (hk : 0<k) : PairFit s u (F c) k := by
  have hu' : 1<u := interval_gt hs hq hp hi
  have hu := zero_lt_one.trans hu'
  have hc := at_peak hs (left hs) hq hp
  have hf := (fit hs hq hc).2.1
  have h₁ := (one_lt_div hf).mp (aspect_strict hs hq hp).2
  have h₂ : u⁻¹*F (-c)<F c :=
    (mul_le_of_le_one_left hf.le (inv_le_one_of_one_le₀ hu'.le)).trans_lt h₁
  obtain ⟨a,b,d,ha,hb,hd,hbal,hr⟩ := rangeV hs hq hp hu ((inside_iff hs hq hp).mpr hi)
  obtain ⟨A,B,D,hA,hB,hD,hbal',hr'⟩ := strictV hs hq hp (inv_pos.mpr hu) h₂
  rw [hc.2.1] at hr
  have hl : Continuous (fun t : ℝ => -(t*B)/u) := by fun_prop
  obtain ⟨m,hm,hm',hE⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds zero_lt_one).and ((hl.tendsto 0).eventually
      (eventually_lt_nhds (show -(0*B)/u<k by simpa using hk)))).filter_mono nhdsWithin_le_nhds)).exists
  have hm₀ := sub_pos.mpr hm'
  have ha₀ := ha.1
  have hA₀ := hA.1
  refine pair_interior hs hu (by positivity) (by positivity) ?_
    (mul_nonpos_of_nonneg_of_nonpos hm₀.le hb) (by positivity)
    (div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hm.le hB)) hu.le)
    hE (blend_bal hu hbal hbal' m) ((blend_price hs hu ⟨hm.le,hm'.le⟩ a A b B d D).trans_lt ?_)
  · rw [mul_div_cancel₀ _ hu.ne']
    linarith only [mul_le_mul_of_nonneg_left ha.2 hm₀.le,mul_le_mul_of_nonneg_left hA.2 hm.le]
  rw [hr]
  linarith only [mul_lt_mul_of_pos_left hr' hm]

end Planar.OK
