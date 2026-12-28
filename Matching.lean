import Truncated
import Crossing
import Remainders

/-! Existence and uniqueness of the two matching parameters in (8.9).
We solve for the ratio first, then check the sign of the resulting slope
using orthogonality, without assuming feasibility of that slope in advance. -/
noncomputable section
open MeasureTheory Set
namespace Planar

def pureMoment (q b : ℝ) : ℝ := b/(1-b)*tailPow q b

variable {q p b : ℝ} {D : ℝ → ℝ}

theorem pureMoment_pos (q : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) : 0 < pureMoment q b :=
  mul_pos (div_pos hb.1 (sub_pos.mpr hb.2)) (tailPow_pos q hb)

theorem Dplus_scale (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    mStar (Dplus p b) q = (1-p)*pureMoment q b := by
  rw [mStar_plus p hb hq,pureMoment]
  ring

theorem Dplus_ratio (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    mStar (Dplus p b) (q+1) = mStar (Dplus p b) q * tailRatio q b := by
  rw [mStar_plus p hb (show 0 < q+1 by linarith),mStar_plus p hb hq,tailRatio]
  have ht := (tailPow_pos q hb).ne'
  have hb' := (sub_pos.mpr hb.2).ne'
  field_simp
  ring

theorem Radius.ratio_mem (hd : Radius D) (hq : 0 < q) (hH : 0 < radiusH D q) :
    0 < mStar D q ∧ mStar D (q+1) / mStar D q ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨μ,hμ,hs,he⟩ := hd.law
  have hne : ¬ ∀ᵐ x ∂μ, x = 0 ∨ x = 1 := by
    intro hx
    rw [(radius_moments hs he hq).1,(momH_eq_zero_iff hs hq).mpr hx] at hH
    exact lt_irrefl _ hH
  have h₀ : 0 < mStar D q := by rw [mStar_eq hs he hq]; exact momR_strict hs hq hne
  have hv : 0 < q+1 := by linarith
  have h₁ : 0 < mStar D (q+1) := by rw [mStar_eq hs he hv]; exact momR_strict hs hv hne
  exact ⟨h₀,div_pos h₁ h₀, (div_lt_one h₀).mpr (sub_pos.mp hH)⟩

/-- The stated integral equation, including the reciprocal case q=1. -/
theorem Radius.unique_knot (hd : Radius D) (hq : 0 < q) (hu : q ≤ 1)
    (hH : 0 < radiusH D q) :
    ∃! b : ℝ, b ∈ Ioo (0:ℝ) 1 ∧
      radiusH D q / mStar D q =
      (∫ t in b..(1:ℝ), (1-t)*t^(q-2)) / (∫ t in b..(1:ℝ), t^(q-2)) := by
  obtain ⟨hr,hd'⟩ := hd.ratio_mem hq hH
  obtain ⟨b,⟨hb,he⟩,hu'⟩ := tailRatio_unique hq hu hd'
  refine ⟨b,⟨hb,?_⟩,?_⟩
  · rw [tailRatio_complement q hb,he,radiusH,sub_div,div_self hr.ne']
  · rintro x ⟨hx,he'⟩
    rw [tailRatio_complement q hx,radiusH,sub_div,div_self hr.ne'] at he'
    exact hu' x ⟨hx,by linarith only [he']⟩

theorem Radius.match_plus (hd : Radius D) (hq : 0 < q) (hu : q ≤ 1)
    (hH : 0 < radiusH D q) :
    ∃ p b : ℝ, p ∈ Ico (0:ℝ) 1 ∧ b ∈ Ioo (0:ℝ) 1 ∧
      mStar D q = mStar (Dplus p b) q ∧ mStar D (q+1) = mStar (Dplus p b) (q+1) := by
  obtain ⟨hr,hd'⟩ := hd.ratio_mem hq hH
  obtain ⟨b,⟨hb,he⟩,_⟩ := tailRatio_unique hq hu hd'
  let p := 1-mStar D q / pureMoment q b
  have hp : p < 1 := sub_lt_self _ (div_pos hr (pureMoment_pos q hb))
  have hm : mStar D q = mStar (Dplus p b) q := by
    rw [Dplus_scale p hb hq,show 1-p = mStar D q / pureMoment q b from sub_sub_cancel _ _,
      div_mul_cancel₀ _ (pureMoment_pos q hb).ne']
  have hn : mStar D (q+1) = mStar (Dplus p b) (q+1) := by
    rw [Dplus_ratio p hb hq,← hm,he,mul_div_cancel₀ _ hr.ne']
  exact ⟨p,b,⟨matched_slope_nonneg hd hq hb hm hn,hp⟩,hb,hm,hn⟩

/-- Any matching parameters must satisfy both prescriptions in the theorem. -/
theorem matching_parameters (hq : 0 < q) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (h₀ : mStar D q = mStar (Dplus p b) q)
    (h₁ : mStar D (q+1) = mStar (Dplus p b) (q+1)) :
    p = 1-mStar D q / pureMoment q b ∧ tailRatio q b = mStar D (q+1)/mStar D q := by
  have hr : 0 < mStar D q := by
    rw [h₀,Dplus_scale p hb hq]
    exact mul_pos (sub_pos.mpr hp.2) (pureMoment_pos q hb)
  constructor
  · rw [h₀,Dplus_scale p hb hq,mul_div_cancel_right₀ _ (pureMoment_pos q hb).ne',
      sub_sub_cancel]
  · rw [h₁,Dplus_ratio p hb hq,← h₀, mul_div_cancel_left₀ _ hr.ne']

theorem matching_unique {p' b' : ℝ} (hq : 0 < q)
    (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (h₀ : mStar D q = mStar (Dplus p b) q) (h₁ : mStar D (q+1) = mStar (Dplus p b) (q+1))
    (hp' : p' ∈ Ico (0:ℝ) 1) (hb' : b' ∈ Ioo (0:ℝ) 1)
    (h₀' : mStar D q = mStar (Dplus p' b') q) (h₁' : mStar D (q+1) = mStar (Dplus p' b') (q+1)) :
    p = p' ∧ b = b' := by
  obtain ⟨he,hf⟩ := matching_parameters hq hp hb h₀ h₁
  obtain ⟨he',hf'⟩ := matching_parameters hq hp' hb' h₀' h₁'
  have h := (tailRatio_strict q).injOn hb hb' (hf.trans hf'.symm)
  rw [h] at he
  exact ⟨he.trans he'.symm,h⟩

end Planar

