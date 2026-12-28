import OKBand

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}

theorem strict_price (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u*F (-c)<F c) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ b≤d ∧ Balance s u a b d ∧ price s u a b d < F c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have hw := (cont_at hs hq hc.1).1
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  rcases hc.2.2.2.eq_or_lt with he|hneg
  · have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
    obtain ⟨p,hp',ep⟩ := ordinary hs hf hc.1 hc.2.2.1
    have em := ordinary_one hs hf hc' he
    obtain ⟨b,d,hb,hbal,heq⟩ := mix_price (u:=u) (a:=1) hs
      (by norm_num) (by ring) hp' (by norm_num) ep em
    exact ⟨1,b,d,by norm_num,hb,hbal,heq.trans_lt (by simpa using hlt)⟩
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
  obtain ⟨b,d,hb,hbal,he⟩ := mix_price hs ha heq hp' hm ep em
  refine ⟨a,b,d,ha,hb,hbal,he.trans_lt ?_⟩
  rcases ha.2.eq_or_lt with rfl|h
  · simpa using h₂
  linarith only [mul_lt_mul_of_pos_left h₃ (sub_pos.mpr h),mul_le_mul_of_nonneg_left h₂.le ha.1]

theorem strict_small (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u*F (-c)<F c) :
    ∃ r, r < (1+2*s)/2 * FG.objective F L c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ratio s u ε < r := by
  obtain ⟨a,b,d,ha,hb,hbal,hlt⟩ := strict_price hs hq hp hu hlt
  rw [(at_peak hs (left hs) hq hp).2.1]
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt
    (show 0<(1+2*s)/2 by positivity))
  refine ⟨r,hr',?_⟩
  filter_upwards [under_budget hs hu,(choose_limit hs hu).eventually
    (upper_limit hs hu ha hb hbal hr)] with ε he hh
  rwa [he.2.2.2] at hh

theorem range_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hcap : u*F c ≤ L (-c)) :
    Tendsto (ratio s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) ↔
      F c ≤ u*F (-c) := by
  refine ⟨fun h => le_of_not_gt fun hlt => ?_,fun h => range_exact hs hq hp hu ⟨h,hcap⟩⟩
  obtain ⟨r,hr,hr'⟩ := strict_small hs hq hp hu hlt
  obtain ⟨ε,hε,hε'⟩ := (hr'.and (h.eventually_const_lt hr)).exists
  exact (lt_asymm hε hε')

end Planar.OK
