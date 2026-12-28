import PlaneTower
import PlaneSegment

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
variable {K : Set Plane} {z y : Plane} {p b t : ℝ} {g : Plane → ℝ}

theorem hom_inj (z : Plane) {r : ℝ} (hr : 0 < r) : Function.Injective (hom z r) := by
  intro x y h
  have h' := congrArg (hom z r⁻¹) h
  simpa only [hom_comp,inv_mul_cancel₀ hr.ne',hom_one] using h'

/-- Compatibility of the centers follows from interpolation at the knot. -/
theorem top_mem (hk : Body K) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hs : dilate K y (1-b) ⊆ dilate K z (1-p*b)) : y ∈ dilate K z (1-p) := by
  let w := hom z (1-p)⁻¹ y
  have hp0 := sub_pos.mpr hp.2
  have hr := sub_pos.mpr ((mul_le_of_le_one_right hp.1 hb.2.le).trans_lt hp.2)
  have hb0 := hb.1
  have he : hom z (1-p) w = y := by
    unfold w
    rw [hom_comp,mul_inv_cancel₀ hp0.ne',hom_one]
  let r := (1-b)/(1-p*b)
  have hu : r < 1 := (div_lt_one hr).mpr (by nlinarith)
  have hw : dilate K w r ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu',heq⟩ := hs (mem_image_of_mem _ hx)
    have e : hom z (1-p*b) (hom w r x) = hom y (1-b) x := by
      rw [← he]
      unfold r
      ext <;> simp [hom] <;> field_simp <;> ring
    rw [← hom_inj z hr (heq.trans e.symm)]
    exact hu'
  exact ⟨w,hk.center_mem hu hw,he⟩

theorem model_right_scale (p : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (ht : b ≤ t) :
    Dplus p b t = (1-p*b)*((1-t)/(1-b)) := by
  have := sub_pos.mpr hb.2
  rw [Dplus_right p hb ht]
  field_simp
  ring_nf
  simp

theorem Shape.two_segments (h : Shape g) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = Dplus p b t) :
    let K := closure (positive g)
    ∃ z ∈ K, ∃ y ∈ dilate K z (1-p),
      (∀ t ∈ Icc 0 b, slice g t = dilate K z (1-p*t)) ∧
      (∀ t ∈ Icc b 1, slice g t = dilate (dilate K z (1-p*b)) y ((1-t)/(1-b))) := by
  have hd := h.extend (Dplus_initial p hb) (Dplus_continuous p b).continuousAt he
  have hr : 1-p*b ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hp.1 hb.2.le).trans hp.2.le),
    sub_le_self _ (mul_nonneg hp.1 hb.1.le)⟩
  have l (t : ℝ) : 1-(1-(1-p*b))*((t-0)/(b-0)) = 1-p*t := by
    have := hb.1
    simp only [sub_zero,sub_sub_cancel]
    field_simp
    ring
  have r (t : ℝ) : 1-(1-(0:ℝ))*((t-b)/(1-b)) = (1-t)/(1-b) := by
    have := sub_pos.mpr hb.2
    field_simp
  have ha (t) (ht : t ∈ Icc (0:ℝ) b) :
      radius g t = radius g 0 * (1-(1-(1-p*b))*((t-0)/(b-0))) := by
    rw [l,hd _ ⟨ht.1,ht.2.trans hb.2.le⟩,Dplus_left p ht.2,h.radius_spec.initial,one_mul]
  obtain ⟨z,hz,hs⟩ := h.segment_exists le_rfl hb.1 hb.2.le hr ha
  simp only [slice_zero,l] at hz hs
  have hc (t) (ht : t ∈ Icc b (1:ℝ)) :
      radius g t = radius g b * (1-(1-0)*((t-b)/(1-b))) := by
    rw [r,hd _ ⟨hb.1.le.trans ht.1,ht.2⟩,model_right_scale p hb ht.1,he _ hb,Dplus_left p le_rfl]
  obtain ⟨y,hy,hf⟩ := h.segment_exists hb.1.le hb.2 le_rfl (left_mem_Icc.mpr zero_le_one) hc
  have hy1 : y ∈ slice g 1 := by
    rw [hf _ (right_mem_Icc.mpr hb.2.le),r]
    exact ⟨_,hy,hom_same _ _⟩
  have hh : dilate (closure (positive g)) y (1-b) ⊆ dilate (closure (positive g)) z (1-p*b) := by
    rw [← hs b (right_mem_Icc.mpr hb.1.le)]
    rintro _ ⟨x,hx,rfl⟩
    have H := h.slice_mix (x:=0) (y:=1) le_rfl zero_le_one
      (sub_nonneg.mpr hb.2.le) hb.1.le (by ring)
    rw [mul_zero,zero_add,mul_one,slice_zero] at H
    simpa only [hom,sub_sub_cancel] using H x hx y hy1
  refine ⟨z,hz,y,top_mem h.body hp hb hh,hs,?_⟩
  intro t ht
  rw [hf t ht,r,hs b (right_mem_Icc.mpr hb.1.le)]

end Planar.Geometry
