import OKLocV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ}
theorem strictV (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u*F (-c)<F c) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ b≤0 ∧ 0≤d ∧ Balance s u a b d ∧ price s u a b d < F c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have hw := (cont_at hs hq hc.1).1
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  rcases hc.2.2.2.eq_or_lt with he|hneg
  · have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
    obtain ⟨p,hp',ep⟩ := ordinary hs hf hc.1 hc.2.2.1
    have em := ordinary_one hs hf hc' he
    obtain ⟨b,d,hb,hd,hbal,heq⟩ := mixV (u:=u) (a:=1) hs
      (by norm_num) (by ring) hp' (by norm_num) ep em
    exact ⟨1,b,d,by norm_num,hb,hd,hbal,heq.trans_lt (by simpa using hlt)⟩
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
  obtain ⟨b,d,hb,hd,hbal,he⟩ := mixV hs ha heq hp' hm ep em
  refine ⟨a,b,d,ha,hb,hd,hbal,he.trans_lt ?_⟩
  rcases ha.2.eq_or_lt with rfl|h
  · simpa using h₂
  linarith only [mul_lt_mul_of_pos_left h₃ (sub_pos.mpr h),mul_le_mul_of_nonneg_left h₂.le ha.1]

theorem rangeV (hs : 0<1+2*s) (hq : QData s F L)
    (hp : LX.Peak F L c) (hu : 0<u) (hi : Inside F L c u) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ b≤0 ∧ 0≤d ∧ Balance s u a b d ∧ price s u a b d = FG.objective F L c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have he : u*(F c/u) = FG.objective F L c := (mul_div_cancel₀ _ hu.ne').trans hc.2.1.symm
  rcases hi.1.eq_or_lt with he'|h₁
  · obtain ⟨⟨_,hf⟩,_⟩ := hq
    have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
    obtain ⟨p,hp',ep⟩ := ordinary hs hf hc.1 hc.2.2.1
    obtain ⟨m,hm,em⟩ := ordinary hs hf hc' hc.2.2.2
    obtain ⟨a,ha,heq⟩ := pick_weight hu hp'.2 hm.2
    obtain ⟨b,d,hb,hd,hbal,he⟩ := mixV hs ha heq hp' hm ep em
    exact ⟨a,b,d,ha,hb,hd,hbal,he.trans (by rw [hc.2.1,← he'];ring)⟩
  have hpos := hp.2.1.trans_eq hc.2.1
  have hg : F c < other F L c := by
    rw [other]
    apply (Real.lt_sqrt hpos.le).mpr
    rw [sq]
    have ht := mul_lt_mul_of_pos_left h₁ hpos
    linarith only [ht,mul_le_mul_of_nonneg_left hi.2 (fit hs hq hc).2.1.le]
  have hm := threshold hs (left hs) hq hp hg
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
  obtain ⟨m,hm',em⟩ := ordinary hs hf hc' hc.2.2.2
  have ep := ordinary_one hs hf hc.1 hm
  obtain ⟨b,d,hb,hd,hbal,heq⟩ := mixV (u:=u) (a:=0) hs
    (by norm_num) (by ring) (by norm_num) hm' ep em
  exact ⟨0,b,d,by norm_num,hb,hd,hbal,heq.trans (by rw [hc.2.1];ring)⟩

end Planar.OK
