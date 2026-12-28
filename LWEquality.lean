import LWScaled
import BGEqual

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

theorem unit_equal (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (ht : t ∈ Ioo (0:ℝ) 1)
    (h : rad (JS.mix A B t) = scale A B t) :
    ∃ w, shell (unit A) w 1 = unit B := by
  have ht' := Ioo_subset_Icc_self ht
  have hp := scale_pos ha hb ht'
  have hu := unit_solid ha
  have hv := unit_solid hb
  have hu' := unit_volume hn ha
  have hv' := unit_volume hn hb
  have h₁ : 0<ratio A B t := div_pos (mul_pos ht.1 (rad_pos ha)) hp
  have h₂ : 0<1-ratio A B t := by
    have hh := (ratio_pair ha hb ht').2
    exact pos_of_mul_pos_right ((mul_pos (sub_pos.mpr ht.2) (rad_pos hb)).trans_eq hh.symm) hp.le
  have he : volume.real (JS.mix (unit A) (unit B) (ratio A B t))=1 := by
    rw [expand_rad hn ha hb ht'] at h
    have hh := mul_left_cancel₀ hp.ne' (h.trans (mul_one (scale A B t)).symm)
    rw [← rad_pow _ hn,hh,one_pow]
  obtain ⟨w,hw⟩ := BG.equal_volume hn hu.compact hv.compact (mix_compact hu hv _)
    hu.convex hv.convex (mix_convex hu hv _) hu.pos h₁ h₂ (by ring)
    (fun _ hx _ hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
    (hu'.trans hv'.symm) (he.trans hu'.symm).le
  refine ⟨w,?_⟩
  rw [hw,shell]
  simp only [one_smul,add_comm w]

theorem to_shell (hb : PR.Solid B) (h : shell (unit A) w 1=unit B) :
    shell A (rad B • w) (rad B/rad A)=B := by
  rw [← rescale,h,undo_unit hb]

theorem to_unit (hb : PR.Solid B) (h : shell A w (rad B/rad A)=B) :
    shell (unit A) ((rad B)⁻¹ • w) 1=unit B := by
  have hu := rescale A B ((rad B)⁻¹ • w)
  rw [smul_inv_smul₀ (rad_pos hb).ne',h] at hu
  have hv := congrArg (fun S => shell S (0:Space n) (rad B)⁻¹) hu
  change shell _ _ _ = unit B at hv
  simpa only [shell,image_image,zero_add,inv_smul_smul₀ (rad_pos hb).ne',image_id'] using hv

theorem self_mix (ca : Convex ℝ A) (w : Space n) (ht : t∈Icc (0:ℝ) 1) :
    JS.mix A (shell A w 1) t = shell A ((1-t) • w) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,ca hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring),?_⟩
    dsimp only
    module
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  dsimp only
  module

end Planar.LW
