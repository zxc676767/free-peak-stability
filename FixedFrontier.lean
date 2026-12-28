import FixedDensity

/-! A second description of feasibility: each fixed r gives a closed
interval of gaps. At its upper end all feasible profiles coincide. -/

noncomputable section
open MeasureTheory Set
namespace Planar
open Compare

variable {q r H a c y : ℝ} {D : ℝ → ℝ}

def fixedGap (q r a : ℝ) :=
  (1-r)*(piM q (hinge a)/rho q (hinge a) - 1)

theorem fixedGap_cont (hq : 0 < q) (r : ℝ) :
    ContinuousOn (fixedGap q r) (Ico (0:ℝ) 1) :=
  continuousOn_const.mul ((hinge_ratio_cont hq).sub continuousOn_const)

theorem fixedGap_zero (hq : 0 < q) (r : ℝ) : fixedGap q r 0 = 0 := by
  rw [fixedGap,pi_hinge_zero hq,rho_hinge_zero hq,div_one,sub_self,mul_zero]

theorem fixedGap_strict (hq : 0 < q) (hr : r < 1) :
    StrictMonoOn (fixedGap q r) (Ico (0:ℝ) 1) :=
  fun _ ha _ hb hab => mul_lt_mul_of_pos_left
    (sub_lt_sub_right (hinge_ratio_strict hq ha hb hab) _) (sub_pos.mpr hr)

theorem MinCandidate.fixedGap_eq (h : MinCandidate q r H a c) (hq : 0 < q) :
    fixedGap q r a = H := by
  rw [fixedGap,(h.params hq).2,mul_sub,mul_div_cancel₀ _ ?_,mul_one,add_sub_cancel_left]
  rw [← (h.matches hq).1]
  exact (mul_pos h.slope (rho_hinge_all_pos hq h.knot)).ne'

namespace FixedCut
variable (h : FixedCut q r y)
include h

theorem maxGap_pos : 0 < fixedGap q r y := by
  rw [← fixedGap_zero h.exponent r]
  exact fixedGap_strict h.exponent h.moment.2 (left_mem_Ico.mpr zero_lt_one)
    ⟨h.knot.1.le,h.knot.2⟩ h.knot.1

theorem gap_candidate (ha : a ∈ Ioc (0:ℝ) y) :
    MinCandidate q r (fixedGap q r a) a (fixedSlope q r a) := by
  have hq := h.exponent
  have hb : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,ha.2.trans_lt h.knot.2⟩
  have hd := rho_hinge_all_pos hq hb
  refine ⟨hb,div_pos (sub_pos.mpr h.moment.2) hd,
    (fixed_cap_iff hq h.knot h.cap hb).mpr ha.2,?_,?_⟩
  · rw [bent_mStar _ hq hb,fixedSlope,div_mul_cancel₀ _ hd.ne',sub_sub_cancel]
  · rw [bent_radiusH _ hq hb,fixedSlope,fixedGap]
    field_simp

theorem gap_mem (hd : Radius D) (hp : Prescribed D q r H) :
    H ∈ Icc (0:ℝ) (fixedGap q r y) := by
  have hq := h.exponent
  have hh : 0 ≤ H := (hd.H_nonneg hq).trans_eq hp.2
  refine ⟨hh,?_⟩
  rcases hh.eq_or_lt with he|hh
  · exact he ▸ h.maxGap_pos.le
  obtain ⟨a,c,hc⟩ := minCandidate_exists_pos hd hp hq hh
  rw [← hc.fixedGap_eq hq]
  exact (fixedGap_strict hq h.moment.2).monotoneOn
    ⟨hc.knot.1.le,hc.knot.2⟩ ⟨h.knot.1.le,h.knot.2⟩ (h.permitted hc).2

theorem gap_inverse (hH : H ∈ Ioc (0:ℝ) (fixedGap q r y)) :
    ∃ a, MinCandidate q r H a (fixedSlope q r a) := by
  have hs : Icc (0:ℝ) y ⊆ Ico 0 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt h.knot.2⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioc h.knot.1.le
    ((fixedGap_cont h.exponent r).mono hs)
    (show H ∈ Ioc (fixedGap q r 0) (fixedGap q r y) by rwa [fixedGap_zero h.exponent])
  exact ⟨a,he ▸ h.gap_candidate ha⟩

theorem maxGap_profile :
    bent y (fixedSlope q r y) = Dplus 0 y := by
  have hd := rho_hinge_all_pos h.exponent h.knot
  have he := h.cap
  unfold hingeCap at he
  ext t
  rw [bent,Dplus,fixedSlope,← he,zero_mul,sub_zero]
  have hy := sub_pos.mpr h.knot.2
  field_simp
  ring

end FixedCut

/-- The saturated hinge has only one possible profile, since its signed
difference with any competitor changes sign at most once. -/
theorem saturated_unique (hd : Radius D) (hq : 0 < q) (hy : y ∈ Ioo (0:ℝ) 1)
    (h0 : mStar D q = mStar (Dplus 0 y) q)
    (h1 : mStar D (q+1) = mStar (Dplus 0 y) (q+1)) :
    ∀ t ∈ Ioo (0:ℝ) 1, D t = Dplus 0 y t := by
  by_contra hn
  have hp := make_pattern hd (left_mem_Ico.mpr zero_lt_one) hy hq h0 h1 hn
  apply gapZ_nonzero hd (Dplus_radius (left_mem_Ico.mpr zero_lt_one) hy) hn
  apply single_crossing_zero hq hp.nice hp.zero hp.first
  intro x hx t ht hxt hn'
  have hl := mul_neg_of_pos_of_neg hx.1 hn'
  rw [gapZ_mul _ _ hx] at hl
  have hxy : y ≤ x := by
    by_contra! he
    rw [Dplus_left 0 he.le,zero_mul,sub_zero] at hl
    linarith only [hl,hd.upper x hx]
  apply nonpos_of_mul_nonpos_right _ ht.1
  rw [gapZ_mul _ _ ht]
  exact plus_terminal_sign hd hy hxy hxt ht.2 hl.le

theorem FixedCut.upper_unique (h : FixedCut q r y) (hd : Radius D)
    (hp : Prescribed D q r (fixedGap q r y)) :
    ∀ t ∈ Ioo (0:ℝ) 1, D t = Dplus 0 y t := by
  have hc := (h.gap_candidate (right_mem_Ioc.mpr h.knot.1)).dataPair
  rw [h.maxGap_profile] at hc
  exact saturated_unique hd h.exponent h.knot (hp.matching hc).1 (hp.matching hc).2

namespace Geometry

theorem fixed_gap_iff {s : ℝ} (hs : 0 < s) (h : FixedCut q r y) :
    (∃ f, Admissible s q r H f) ↔ H ∈ Icc (0:ℝ) (fixedGap q r y) := by
  constructor
  · rintro ⟨f,hf⟩
    exact h.gap_mem (hf.1.toShape_spec hs).radius_spec hf.2
  · rintro ⟨hh,hl⟩
    rcases hh.eq_or_lt with h0|hh
    · obtain ⟨z,hz⟩ := unit_ball_body.nonempty
      obtain ⟨hf,he⟩ := affine_density_attains hs unit_ball_body hz
        (show r ∈ Icc (0:ℝ) 1 from ⟨h.moment.1.le,h.moment.2.le⟩)
      have hq := h.exponent
      exact ⟨_,hf,(he q hq).1,by rw [radiusH,(he q hq).1,(he (q+1) (by linarith)).1,sub_self,h0]⟩
    obtain ⟨a,hc⟩ := h.gap_inverse ⟨hh,hl⟩
    obtain ⟨f,hf,_⟩ := (minus_minimum hc hs h.exponent).1
    exact ⟨f,hf⟩

theorem max_gap_family {s : ℝ} {f : Plane → ℝ} (hs : 0 < s) (h : FixedCut q r y) :
    Admissible s q r (fixedGap q r y) f ↔ MinusFamily s y (fixedSlope q r y) f := by
  have hc := h.gap_candidate (right_mem_Ioc.mpr h.knot.1)
  rw [← minus_family_iff hc hs h.exponent]
  refine ⟨fun hf => ⟨hf,?_⟩,And.left⟩
  have hd := (hf.1.toShape_spec hs).radius_spec
  apply (hc.optimal h.exponent hd hf.2).2.mpr
  rw [h.maxGap_profile]
  exact h.upper_unique hd hf.2

end Geometry
end Planar
