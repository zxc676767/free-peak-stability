import PlaneTower
import PlaneRadius

/-! The converse construction for (8.9) with two centers. The admissible
peak may be anywhere in the last extrapolated early level. Intersecting
the two affine families makes concavity across the knot explicit. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry

def early (K : Set Plane) (z : Plane) (p t : ℝ) := dilate K z (1-p*t)
def late (K : Set Plane) (z y : Plane) (p b t : ℝ) :=
  dilate (early K z p b) y ((1-t)/(1-b))
def joined (K : Set Plane) (z y : Plane) (p b t : ℝ) :=
  early K z p t ∩ late K z y p b t

variable {K : Set Plane} {z y : Plane} {p b t : ℝ}

theorem early_scale_pos (hp : p ∈ Ico (0:ℝ) 1) (ht : t ≤ 1) :
    0 < 1-p*t :=
  sub_pos.mpr ((mul_le_of_le_one_right hp.1 ht).trans_lt hp.2)

theorem early_body (hk : Body K) (z : Plane) (hp : p ∈ Ico (0:ℝ) 1) (ht : t ≤ 1) :
    Body (early K z p t) :=
  hk.dilate z (early_scale_pos hp ht)

theorem early_mono (hk : Body K) (hz : z ∈ K) (hp : p ∈ Ico (0:ℝ) 1)
    {v : ℝ} (htv : t ≤ v) (hv : v ≤ 1) : early K z p v ⊆ early K z p t :=
  dilate_mono hk.convex hz (early_scale_pos hp hv).le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left htv hp.1) _)

theorem join_scale (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    (1-t)/(1-b)*(1-p*b) = (1-p*t) + (b-t)*(1-p)/(1-b) := by
  have hn := (sub_pos.mpr hb.2).ne'
  field_simp
  ring

theorem late_as_image (K : Set Plane) (z w : Plane)
    (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (ht : t ≤ 1) :
    late K z (hom z (1-p*1) w) p b t =
      hom z (1-p*t) '' dilate K w (((1-t)/(1-b)*(1-p*b))/(1-p*t)) := by
  unfold late early dilate
  rw [image_image,image_image]
  apply image_congr
  intro x _
  have h₁ := (sub_pos.mpr hb.2).ne'
  have h₂ := (early_scale_pos hp ht).ne'
  ext <;> simp [hom] <;> field_simp <;> ring

theorem joined_left (hk : Body K) (_hz : z ∈ K) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
  (hy : y ∈ early K z p 1)
    (ht : t ∈ Icc (0:ℝ) b) :
    joined K z y p b t = early K z p t := by
  rcases hy with ⟨w,hw,rfl⟩
  have ht' := ht.2.trans hb.2.le
  have hh : 1 ≤ ((1-t)/(1-b)*(1-p*b))/(1-p*t) := by
    rw [one_le_div (early_scale_pos hp ht'),join_scale p hb t]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
      (sub_nonneg.mpr hp.2.le)) (sub_nonneg.mpr hb.2.le))
  apply inter_eq_self_of_subset_left
  rw [late_as_image K z w hp hb ht']
  have h := dilate_mono hk.convex hw zero_le_one hh
  rw [dilate_one] at h
  exact image_mono h

theorem joined_right (hk : Body K) (_hz : z ∈ K) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
  (hy : y ∈ early K z p 1)
    (ht : t ∈ Icc b (1:ℝ)) :
    joined K z y p b t = late K z y p b t := by
  rcases hy with ⟨w,hw,rfl⟩
  have hh : ((1-t)/(1-b)*(1-p*b))/(1-p*t) ≤ 1 := by
    rw [div_le_one (early_scale_pos hp ht.2),join_scale p hb t]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sub_nonneg.mpr hp.2.le))
      (sub_nonneg.mpr hb.2.le))
  have hn : 0 ≤ ((1-t)/(1-b)*(1-p*b))/(1-p*t) :=
    div_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb.2.le))
      (early_scale_pos hp hb.2.le).le) (early_scale_pos hp ht.2).le
  apply inter_eq_self_of_subset_right
  rw [late_as_image K z w hp hb ht.2]
  have h := dilate_mono hk.convex hw hn hh
  rw [dilate_one] at h
  exact image_mono h

variable (hk : Body K) (hz : z ∈ K) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
  (hy : y ∈ early K z p 1)
include hk hz hp hb hy

theorem joined_zero : joined K z y p b 0 = K := by
  rw [joined_left hk hz hp hb hy (left_mem_Icc.mpr hb.1.le),early,mul_zero,sub_zero,dilate_one]

theorem joined_one : joined K z y p b 1 = {y} := by
  rw [joined_right hk hz hp hb hy (right_mem_Icc.mpr hb.2.le),late,sub_self,zero_div,
    dilate_zero (early_body hk z hp hb.2.le).nonempty]

theorem joined_tower : Tower (joined K z y p b) := by
  have hl := early_body hk z hp hb.2.le
  have hym : y ∈ early K z p b := early_mono hk hz hp hb.2.le le_rfl hy
  have hn (t : ℝ) (ht : t ≤ 1) : 0 ≤ (1-t)/(1-b) :=
    div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hb.2.le)
  refine ⟨by rw [joined_zero hk hz hp hb hy]; exact hk,
    by rw [joined_one hk hz hp hb hy]; exact singleton_nonempty _,?_,?_,?_,?_⟩
  · intro u _
    exact (dilate_compact hk.compact _ _).isClosed.inter (dilate_compact hl.compact _ _).isClosed
  · intro x
    have he : {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ joined K z y p b t} =
        {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ early K z p t} ∩
        {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ late K z y p b t} := by
      ext t
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
    rw [he]
    exact (dilate_fibre hk.compact z x isCompact_Icc
      (D := fun t => 1-p*t) (by fun_prop)).inter (dilate_fibre hl.compact y x
        isCompact_Icc (D := fun t => (1-t)/(1-b)) (by fun_prop))
  · intro t _ u hu htu
    exact inter_subset_inter (early_mono hk hz hp htu hu.2)
      (dilate_mono hl.convex hym (hn u hu.2) (div_le_div_of_nonneg_right
        (sub_le_sub_left htu _) (sub_nonneg.mpr hb.2.le)))
  · intro t ht u hu a d ha hd had x hx w hw
    constructor
    · have he : 1-p*(a*t+d*u) = a*(1-p*t)+d*(1-p*u) := by linarith only [had]
      rw [early,he]
      exact dilate_mix hk.convex hz (early_scale_pos hp ht.2).le
        (early_scale_pos hp hu.2).le ha hd had x hx.1 w hw.1
    · have he : (1-(a*t+d*u))/(1-b) = a*((1-t)/(1-b))+d*((1-u)/(1-b)) := by
        rw [← mul_div_assoc,← mul_div_assoc,← add_div]
        congr 1
        linarith only [had]
      rw [late,he]
      exact dilate_mix hl.convex hym (hn t ht.2) (hn u hu.2) ha hd had x hx.2 w hw.2

theorem joined_radius : ∀ t ∈ Icc (0:ℝ) 1,
    radius (roof (joined K z y p b)) t = Dplus p b t := by
  intro t ht
  have h := joined_tower hk hz hp hb hy
  rcases ht.1.eq_or_lt with ht0|ht0
  · rw [← ht0,radius,if_pos rfl,Dplus_initial p hb]
  rw [radius,if_neg ht0.ne',h.levels ⟨ht0,ht.2⟩,h.support,joined_zero hk hz hp hb hy]
  rcases le_total t b with htb|htb
  · rw [joined_left hk hz hp hb hy ⟨ht.1,htb⟩,early,area_dilate,
      mul_div_cancel_right₀ _ hk.pos.ne',Real.sqrt_sq (early_scale_pos hp ht.2).le,
      Dplus_left p htb]
  · have he : (1-t)/(1-b)*(1-p*b) = Dplus p b t := by
      rw [Dplus_right p hb htb]
      have hn := (sub_pos.mpr hb.2).ne'
      field_simp
      ring
    have hn : 0 ≤ (1-t)/(1-b)*(1-p*b) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb.2.le))
        (early_scale_pos hp hb.2.le).le
    rw [joined_right hk hz hp hb hy ⟨htb,ht.2⟩,late,area_dilate,early,area_dilate,
      ← mul_assoc, mul_div_cancel_right₀ _ hk.pos.ne',← mul_pow,Real.sqrt_sq hn,he]

end Planar.Geometry

