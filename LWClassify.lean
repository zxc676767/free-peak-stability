import LWEquality

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

theorem shell_equal (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (h : shell A w (rad B/rad A)=B)
    (ht : t∈Icc (0:ℝ) 1) : rad (JS.mix A B t)=scale A B t := by
  rw [expand_rad hn ha hb ht]
  have hx := ratio_mem ha hb ht
  have he : volume.real (JS.mix (unit A) (unit B) (ratio A B t))=1 := by
    rw [← to_unit hb h,self_mix (unit_solid ha).convex _ hx,shell_vol _ _ zero_le_one,
      one_pow,one_mul,unit_volume hn ha]
  rw [rad_one he,mul_one]

theorem volume_iff (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (ht : t∈Icc (0:ℝ) 1) :
    volume.real (JS.mix A B t)=(scale A B t)^n ↔
      rad (JS.mix A B t)=scale A B t := by
  rw [← rad_pow _ hn]
  exact pow_left_inj₀ ((scale_pos ha hb ht).le.trans (scale_le_rad hn ha hb ht))
    (scale_pos ha hb ht).le hn.ne'

theorem equal_iff (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (ht : t∈Ioo (0:ℝ) 1) :
    volume.real (JS.mix A B t)=(scale A B t)^n ↔
      ∃ w, shell A w (rad B/rad A)=B := by
  have ht' := Ioo_subset_Icc_self ht
  rw [volume_iff hn ha hb ht']
  constructor
  · intro h
    obtain ⟨w,hw⟩ := unit_equal hn ha hb ht h
    exact ⟨_,to_shell hb hw⟩
  rintro ⟨w,hw⟩
  exact shell_equal hn ha hb hw ht'

/-- Equality for one interior weight fixes the homothety ratio and
forces equality on the whole closed interval. -/
theorem one_implies_all (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B) :
    (∃ t∈Ioo (0:ℝ) 1, volume.real (JS.mix A B t)=(scale A B t)^n) ↔
      (∀ t∈Icc (0:ℝ) 1, volume.real (JS.mix A B t)=(scale A B t)^n) := by
  constructor
  · rintro ⟨t,ht,he⟩ s hs
    obtain ⟨w,hw⟩ := (equal_iff hn ha hb ht).mp he
    exact (volume_iff hn ha hb hs).mpr (shell_equal hn ha hb hw hs)
  intro he
  exact ⟨1/2,⟨by norm_num,by norm_num⟩,he _ ⟨by norm_num,by norm_num⟩⟩

theorem strict (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (h : ¬ ∃ w, shell A w (rad B/rad A)=B) (ht : t∈Ioo (0:ℝ) 1) :
    (scale A B t)^n < volume.real (JS.mix A B t) := by
  have ht' := Ioo_subset_Icc_self ht
  have hx := pow_le_pow_left₀ (scale_pos ha hb ht').le (scale_le_rad hn ha hb ht') n
  rw [rad_pow _ hn] at hx
  exact hx.lt_of_ne fun e => h ((equal_iff hn ha hb ht).mp e.symm)

end Planar.LW
