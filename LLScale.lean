import LLArea

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

/-- Positive homothety of the projected bases, with arbitrary center
and unrestricted ratio. -/
def Homothetic (A B : Set (LI.E n)) : Prop :=
  ∃ (w : LI.Z n) (r : ℝ), 0<r ∧ LI.base A = (fun x => w+r • x) '' LI.base B

theorem Homothetic.of_parallel (h : LK.Parallel A B) : Homothetic A B := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,1,one_pos,by simpa only [one_smul] using hw⟩

theorem reverse {w : LI.Z n} (hr : 0<r)
    (he : LI.base A = (fun x => w+r • x) '' LI.base B) :
    LI.base B = (fun x => -(r⁻¹ • w)+r⁻¹ • x) '' LI.base A := by
  rw [he,image_image]
  simp only [smul_add,inv_smul_smul₀ hr.ne',neg_add_cancel_left,image_id']

theorem project (B : Set (LI.E n)) (w : LI.Z n) (r : ℝ) :
    LI.base ((fun x : LI.E n => (w,0)+x) '' (r • B)) =
      (fun x => w+r • x) '' LI.base B := by
  ext t
  constructor
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩

theorem enlarge (ha : IsCompact A) (cb : Convex ℝ B) (hb : volume.real B=1)
    (hr : 0<r) (hr' : r≤1) (z : LI.E n) :
    ∃ t : LI.E n, volume.real (A \ ((fun x => t+x) '' B)) ≤
      volume.real (A \ ((fun x => z+x) '' (r • B))) := by
  have hn : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,measureReal_empty] at hb
    exact zero_ne_one hb
  obtain ⟨p,hp⟩ := hn
  let t := z-(1-r) • p
  have hi : ((fun x => z+x) '' (r • B)) ⊆ ((fun x => t+x) '' B) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,cb hx hp hr.le (sub_nonneg.mpr hr') (by ring),?_⟩
    dsimp only [t]
    rw [add_comm (r • x),← add_assoc,sub_add_cancel]
  exact ⟨t,measureReal_mono (diff_subset_diff_right hi)
    (measure_ne_top_of_subset diff_subset ha.measure_lt_top.ne)⟩

theorem middle_comm (A B : Set (LI.E n)) : LI.middle A B = LI.middle B A := by
  rw [LI.middle,LI.middle,show (1-1/2:ℝ)=1/2 by norm_num,add_comm]

theorem swap (ha : IsCompact A) (hb : IsCompact B) (hv : volume.real A=volume.real B)
    (z : LI.E n) :
    volume.real (A \ ((fun x => -z+x) '' B)) = volume.real (B \ ((fun x => z+x) '' A)) := by
  have hc : IsCompact ((fun x => z+x) '' A) := ha.image (continuous_const.add continuous_id)
  have h₁ := measureReal_inter_add_diff (μ:=volume) hb.measurableSet hc.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff (μ:=volume) hc.measurableSet hb.measure_lt_top.ne
  rw [inter_comm] at h₂
  rw [← LK.vol_translate _ z,image_diff (add_right_injective z),image_image]
  simp only [add_neg_cancel_left,image_id']
  rw [LK.vol_translate,hv] at h₁
  exact add_left_cancel (h₁.trans h₂.symm)

end Planar.LL
