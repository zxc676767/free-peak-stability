import OKWPrice
import OKWeighted

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}

variable {F L : ℝ → ℝ}
theorem peak_nonpos (hs : 0<1+2*s) (hq : QData s F L)
    (hp : LX.Peak F L c) : c≤0 := by
  letI := ν_prob hs
  have hc := hp.1
  have hh := left hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have hu := (Z_pos hs).mono fun _ h => h.le
  have h0 : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have hz := HP.quantile_pos hf h0
  have hg : F 0 < other F L 0 := by
    rw [other,neg_zero]
    apply (Real.lt_sqrt hz.le).mpr
    rw [sq]
    exact mul_lt_mul_of_pos_left (strict_tilt hs hf hl) hz
  have hle : F 0 ≤ FG.objective F L c :=
    (show F 0 ≤ min (F 0) (other F L 0) from le_min le_rfl hg.le).trans
      (hp.2.2 (Ioo_subset_Icc_self h0))
  by_contra! h
  exact not_le.mpr (median_side hf (Z_meas s) hu (Z_atomless hs 1) hh.1 h0
      (Ioo_subset_Icc_self hc) le_rfl h) (hle.trans (min_le_left ..))

theorem large_price (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u⁻¹*L (-c)<F c) :
    ∃ b d e, 0≤b ∧ 0≤d ∧ 0≤e ∧ Balance₂ s u b d e ∧ price₂ s u b d e < F c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have hn := peak_nonpos hs hq hp
  have hx : cutoff (LB.unit.prod (ν s)) (W s) ≤ (1+-c)/2 := by linarith only [hn,(left hs).2]
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  rcases hx.eq_or_lt with he|hneg
  · have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
    obtain ⟨p,hp',ep⟩ := ordinary hs hf hc.1 hc.2.2.1
    have em := weighted_one hs hl hc' he
    obtain ⟨b,d,e,hb,hd,he,hbal,heq⟩ := wall_price (a:=1) hs hu
      (by norm_num) (by ring) hp' (by norm_num) ep em
    exact ⟨b,d,e,hb,hd,he,hbal,heq.trans_lt (by simpa using hlt)⟩
  have h₁ : c<1-2*cutoff (LB.unit.prod (ν s)) (W s) := by linarith only [hneg]
  have hw : ContinuousAt (fun y => L (-y)) c := by
    have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
    have hco : ContinuousOn L (Ioo (-1:ℝ) 1) := by
      simpa only [interior_Icc] using hl.strict.concaveOn.continuousOn_interior
    exact (hco.continuousAt (isOpen_Ioo.mem_nhds hc')).comp continuousAt_id.neg
  have ht : ∀ᶠ y in 𝓝 c, u⁻¹*L (-y)<F c :=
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
  obtain ⟨m,hm,em⟩ := weighted hs hl hi' (by linarith only [hy'])
  obtain ⟨a,ha,heq⟩ := pick_weight (inv_pos.mpr hu) hp'.2 hm.2
  obtain ⟨b,d,e,hb,hd,he',hbal,he⟩ := wall_price hs hu ha heq hp' hm ep em
  refine ⟨b,d,e,hb,hd,he',hbal,he.trans_lt ?_⟩
  rcases ha.2.eq_or_lt with rfl|h
  · simpa using h₂
  linarith only [mul_lt_mul_of_pos_left h₃ (sub_pos.mpr h),mul_le_mul_of_nonneg_left h₂.le ha.1]

theorem strict_large (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u⁻¹*L (-c)<F c) :
    ∃ r, r < (1+2*s)/2 * FG.objective F L c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ratio s u ε < r := by
  obtain ⟨b,d,e,hb,hd,he',hbal,hlt⟩ := large_price hs hq hp hu hlt
  rw [(at_peak hs (left hs) hq hp).2.1]
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt
    (show 0<(1+2*s)/2 by positivity))
  refine ⟨r,hr',?_⟩
  filter_upwards [under_budget hs hu,(choose_limit hs hu).eventually
    (upper_limit₂ hs hu hb hd he' hbal hr)] with ε he hh
  rwa [he.2.2.2] at hh


end Planar.OK
