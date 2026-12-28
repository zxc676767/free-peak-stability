import Crossing
import Matching
import Mellin
import Prefix

/-! The sign pattern of the difference with a matched broken radius.
All signs are derived from the support condition, concavity and the
two moment constraints. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

variable {D E Z : ℝ → ℝ} {p b q : ℝ}

theorem radius_interior_continuous (hd : Radius D) (t : ℝ) (ht : t ∈ J) :
    ContinuousAt D t := by
  have h := hd.concave.continuousOn_interior
  rw [interior_Icc] at h
  exact h.continuousAt (isOpen_Ioo.mem_nhds ht)

theorem gapZ_continuous (hd : Radius D) (he : Radius E) (t : ℝ) (ht : t ∈ J) :
    ContinuousAt (gapZ D E) t := by
  have h : gapZ D E =ᶠ[𝓝 t] fun x => (1-D x)/x - (1-E x)/x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact gapZ_eq D E hx
  exact (((continuousAt_const.sub (radius_interior_continuous hd t ht)).div
    continuousAt_id ht.1.ne').sub ((continuousAt_const.sub (radius_interior_continuous he t ht)).div
    continuousAt_id ht.1.ne')).congr h.symm

theorem gapZ_mul (D E : ℝ → ℝ) {t : ℝ} (ht : t ∈ J) :
    t * gapZ D E t = E t - D t := by
  rw [gapZ_eq D E ht,mul_sub,mul_div_cancel₀ _ ht.1.ne',mul_div_cancel₀ _ ht.1.ne']
  ring

theorem gapZ_zero_moment (hd : Radius D) (he : Radius E) (hq : 0 < q)
    (hm : mStar D q = mStar E q) : rho q (gapZ D E) = 0 := by
  obtain ⟨μ,hμ,_,hD⟩ := hd.law
  obtain ⟨ν,hν,_,hE⟩ := he.law
  have hz (t : ℝ) (ht : t ∈ J) : gapZ D E t = cdfL μ t - cdfL ν t := by
    rw [gapZ_eq D E ht,hD t ht,hE t ht,sub_sub_cancel,sub_sub_cancel,
      mul_div_cancel_left₀ _ ht.1.ne',mul_div_cancel_left₀ _ ht.1.ne']
  rw [mStar_via_rho (nice_cdfL μ) hD hq,mStar_via_rho (nice_cdfL ν) hE hq,
    sub_right_inj] at hm
  rw [rho_congr q hz]
  unfold rho
  simp only [mul_sub]
  rw [integral_sub ((nice_cdfL μ).ir hq) ((nice_cdfL ν).ir hq)]
  exact sub_eq_zero.mpr hm

theorem gapZ_nonzero (hd : Radius D) (he : Radius E)
    (hne : ¬ ∀ t ∈ J, D t = E t) : ¬ ∀ᵐ t ∂unitM, gapZ D E t = 0 := by
  intro hz
  have h : EqOn (gapZ D E) (fun _ => 0) J :=
    Measure.eqOn_Ioo_of_ae_eq volume hz
      (fun t ht => (gapZ_continuous hd he t ht).continuousWithinAt) continuousOn_const
  apply hne
  intro t ht
  have ht' : gapZ D E t = 0 := h ht
  have h₀ := gapZ_mul D E ht
  rw [ht',mul_zero] at h₀
  exact (sub_eq_zero.mp h₀.symm).symm

/-- Orthogonality forces a knot of positive sign and a later negative value. -/
theorem pattern_signs (hb : b ∈ J) (hq : 0 < q) (hz : Nice Z)
    (h₀ : rho q Z = 0) (h₁ : piM q Z = 0) (hne : ¬ ∀ᵐ t ∂unitM, Z t = 0)
    (hl : MonotoneOn Z (Ioc (0:ℝ) b))
    (hr : ∀ x y : ℝ, b ≤ x → x < y → y < 1 → Z x ≤ 0 → Z y ≤ 0) :
    0 < Z b ∧ ∃ x ∈ Ioo b 1, Z x < 0 := by
  constructor
  · by_contra! h
    apply hne
    apply single_crossing_zero hq hz h₀ h₁
    intro _ _ y hy _ _
    rcases le_or_gt y b with h'|h'
    · exact (hl ⟨hy.1,h'⟩ ⟨hb.1,le_rfl⟩ h').trans h
    · exact hr b y le_rfl h' hy.2 h
  · by_contra! h
    have hn : Nice (fun t => (-1)*Z t) := (nice_const _).mul hz
    have hn₀ : rho q (fun t => (-1)*Z t) = 0 := by rw [rho_mul,h₀,mul_zero]
    have hn₁ : piM q (fun t => (-1)*Z t) = 0 := by rw [pi_mul,h₁,mul_zero]
    have hm : ∀ x ∈ J, ∀ y ∈ J, x < y → (-1)*Z x < 0 → (-1)*Z y ≤ 0 := by
      intro x hx y hy hxy hx'
      rcases le_or_gt y b with h'|h'
      · have hle := hl ⟨hx.1,hxy.le.trans h'⟩ ⟨hy.1,h'⟩ hxy.le
        linarith only [hle,hx']
      · linarith only [h y ⟨h',hy.2⟩]
    apply hne
    filter_upwards [single_crossing_zero hq hn hn₀ hn₁ hm] with t ht
    simpa using ht

theorem pattern_root (hb : b ∈ J) (hc : ∀ t ∈ J, ContinuousAt Z t)
    (hp : 0 < Z b) (hn : ∃ x ∈ Ioo b 1, Z x < 0)
    (hr : ∀ x y : ℝ, b ≤ x → x < y → y < 1 → Z x ≤ 0 → Z y ≤ 0)
    (hrs : ∀ x y : ℝ, b ≤ x → x < y → y < 1 → Z x < 0 → Z y < 0) :
    ∃ y ∈ Ioo b 1, (∀ t ∈ Ioo b y, 0 ≤ Z t) ∧ Z y = 0 ∧
      (∀ t ∈ Ioo y 1, Z t ≤ 0) ∧ ∃ t ∈ Ioo b y, 0 < Z t := by
  obtain ⟨x,hx,hneg⟩ := hn
  have hcx : ContinuousOn Z (Icc b x) :=
    fun t ht => (hc t ⟨hb.1.trans_le ht.1,ht.2.trans_lt hx.2⟩).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' hx.1.le hcx
    (show (0:ℝ) ∈ Ioo (Z x) (Z b) from ⟨hneg,hp⟩)
  have hy1 := hy.2.trans hx.2
  refine ⟨y,⟨hy.1,hy1⟩,?_,he,?_,?_⟩
  · intro t ht
    exact le_of_not_gt (fun h => (hrs t y ht.1.le ht.2 hy1 h).ne he)
  · intro t ht
    exact hr y t hy.1.le ht.1 ht.2 he.le
  · have hcy : ContinuousOn Z (Icc b y) :=
      hcx.mono (Icc_subset_Icc le_rfl hy.2.le)
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' hy.1.le hcy
      (show Z b/2 ∈ Ioo (Z y) (Z b) from ⟨by linarith,by linarith⟩)
    exact ⟨t,ht,by linarith⟩

theorem make_pattern (hd : Radius D) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ J) (hq : 0 < q)
    (h0 : mStar D q = mStar (Dplus p b) q)
    (h1 : mStar D (q+1) = mStar (Dplus p b) (q+1))
    (hne : ¬ ∀ t ∈ J, D t = Dplus p b t) :
    Pattern q b (gapZ D (Dplus p b)) := by
  let Z := gapZ D (Dplus p b)
  have he := Dplus_radius hp hb
  have hz : Nice Z := nice_gapZ hd he
  have hc : ∀ t ∈ J, ContinuousAt Z t := gapZ_continuous hd he
  have hr : rho q Z = 0 := gapZ_zero_moment hd he hq h0
  have hi : piM q Z = 0 := by
    have h := gapZ_zero_moment hd he (show 0 < q+1 by linarith) h1
    rw [rho,add_sub_cancel_right] at h
    exact h
  obtain ⟨μ,hμ,hs,hD⟩ := hd.law
  have hl (t : ℝ) (ht : t ∈ Ioc (0:ℝ) b) : Z t = cdfL μ t - p := by
    have ht' : t ∈ J := ⟨ht.1,ht.2.trans_lt hb.2⟩
    unfold Z
    rw [gapZ_eq D _ ht',hD t ht',Dplus_as_z p b ht.1,zPlus_left p ht.1 ht.2,
      sub_sub_cancel,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne',
      mul_div_cancel_left₀ _ ht.1.ne']
  have hm : MonotoneOn Z (Ioc (0:ℝ) b) := by
    intro x hx y hy hxy
    rw [hl x hx,hl y hy]
    exact sub_le_sub_right (cdfL_mono μ hxy) p
  have ht : ∀ x y : ℝ, b ≤ x → x < y → y < 1 → Z x ≤ 0 → Z y ≤ 0 := by
    intro x y hx hxy hy h
    have hx' : x ∈ J := ⟨hb.1.trans_le hx,hxy.trans hy⟩
    have hy' : y ∈ J := ⟨hx'.1.trans hxy,hy⟩
    apply nonpos_of_mul_nonpos_right _ hy'.1
    unfold Z
    rw [gapZ_mul D _ hy']
    apply plus_terminal_sign hd hb hx hxy hy
    rw [← gapZ_mul D _ hx']
    exact mul_nonpos_of_nonneg_of_nonpos hx'.1.le h
  have ht' : ∀ x y : ℝ, b ≤ x → x < y → y < 1 → Z x < 0 → Z y < 0 := by
    intro x y hx hxy hy h
    have hx' : x ∈ J := ⟨hb.1.trans_le hx,hxy.trans hy⟩
    have hy' : y ∈ J := ⟨hx'.1.trans hxy,hy⟩
    apply neg_of_mul_neg_right _ hy'.1.le
    unfold Z
    rw [gapZ_mul D _ hy']
    apply plus_terminal_strict hd hb hx hxy hy
    rw [← gapZ_mul D _ hx']
    exact mul_neg_of_pos_of_neg hx'.1 h
  obtain ⟨hpos,hneg⟩ := pattern_signs hb hq hz hr hi (gapZ_nonzero hd he hne) hm ht
  exact ⟨hz,hc,hr,hi,⟨μ,p,hμ,hs,fun _ h => hl _ ⟨h.1,h.2.le⟩⟩,
    pattern_root hb hc hpos hneg ht ht'⟩

end Planar.Compare

