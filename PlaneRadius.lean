import PlaneHomothety
import Profiles

/-! Concavity of the radius follows from the superlevel inclusions and
the section proof of planar Brunn–Minkowski. The zero level is taken
to be the closure of the positive set. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Geometry

def slice (g : Plane → ℝ) (t : ℝ) :=
  if t = 0 then closure (positive g) else level g t

variable {g : Plane → ℝ} {x y a b t : ℝ}

@[simp] theorem slice_zero (g : Plane → ℝ) : slice g 0 = closure (positive g) := by
  simp [slice]

theorem slice_pos (g : Plane → ℝ) (ht : 0 < t) : slice g t = level g t := if_neg ht.ne'

namespace Shape
variable (h : Shape g)
include h

theorem slice_compact (ht : 0 ≤ t) : IsCompact (slice g t) := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,slice_zero]
    exact h.compact
  · rw [slice_pos _ hp]
    exact h.level_compact hp

theorem slice_convex (ht : 0 ≤ t) : Convex ℝ (slice g t) := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,slice_zero]
    exact h.body.convex
  · rw [slice_pos _ hp]
    exact h.level_convex hp

theorem slice_eq (ht : 0 ≤ t) :
    slice g t = closure (positive g ∩ level g t) := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,slice_zero,inter_eq_self_of_subset_left (show positive g ⊆ level g 0 from
      fun _ _ => h.nonneg _)]
  · rw [slice_pos _ hp,inter_eq_self_of_subset_right (level_sub g hp),
      (h.level_compact hp).isClosed.closure_eq]

theorem slice_ne (ht : t ∈ Icc (0:ℝ) 1) : (slice g t).Nonempty := by
  obtain ⟨z,hz⟩ := h.peak
  rw [h.slice_eq ht.1]
  exact ⟨z,subset_closure ⟨show 0 < g z by rw [hz]; exact zero_lt_one,ht.2.trans_eq hz.symm⟩⟩

theorem slice_mix (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Mix a b (slice g x) (slice g y) (slice g (a*x+b*y)) := by
  have hc := (h.slice_compact (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))).isClosed
  rw [h.slice_eq hx,h.slice_eq hy]
  intro u hu v hv
  apply closure_minimal (s := positive g ∩ level g y)
    (t := (fun v' => a • u + b • v') ⁻¹' slice g (a*x+b*y)) _ (hc.preimage (by fun_prop)) hv
  intro v' hv'
  apply closure_minimal (s := positive g ∩ level g x)
    (t := (fun u' => a • u' + b • v') ⁻¹' slice g (a*x+b*y)) _ (hc.preimage (by fun_prop)) hu
  intro u' hu'
  rw [h.slice_eq (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
  refine subset_closure ⟨h.concave.1 hu'.1 hv'.1 ha hb hab,?_⟩
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hu'.2 ha)
    (mul_le_mul_of_nonneg_left hv'.2 hb)) (h.concave.2 hu'.1 hv'.1 ha hb hab)

theorem slice_area (ht : 0 ≤ t) :
    area (slice g t) = radius g t ^ 2 * area (closure (positive g)) := by
  rcases ht.eq_or_lt with h0|hp
  · simp [← h0,radius]
  · rw [slice_pos _ hp,h.radius_sq hp,div_mul_cancel₀ _ h.pos.ne']

omit h in
theorem radius_nonneg (g : Plane → ℝ) (t : ℝ) : 0 ≤ radius g t := by
  unfold radius
  split
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem slice_body (ht : 0 ≤ t) (hp : 0 < radius g t) : Body (slice g t) :=
  ⟨h.slice_compact ht,h.slice_convex ht,by rw [h.slice_area ht]; exact mul_pos (sq_pos_of_pos hp) h.pos⟩

theorem radius_upper (ht : 0 < t) : radius g t ≤ 1 := by
  have he : area (level g t) ≤ area (closure (positive g)) :=
    measureReal_mono ((level_sub g ht).trans subset_closure) h.compact.measure_lt_top.ne
  have hu : radius g t ^ 2 ≤ 1 := by rw [h.radius_sq ht]; exact (div_le_one h.pos).mpr he
  nlinarith

theorem radius_spec : Radius (radius g) := by
  refine ⟨⟨convex_Icc _ _,?_⟩,by simp [radius],radius_nonneg _ _,fun _ ht => h.radius_upper ht.1⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with h0|ha
  · rw [← h0,zero_add] at hab
    simp [← h0,hab]
  rcases hb.eq_or_lt with h0|hb
  · rw [← h0,add_zero] at hab
    simp [← h0,hab]
  have hm := h.slice_mix hx.1 hy.1 ha.le hb.le hab
  have ht := add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)
  have hc := h.slice_compact ht
  have hn := radius_nonneg g (a*x+b*y)
  suffices harea : (a*radius g x + b*radius g y)^2 * area (closure (positive g)) ≤
      area (slice g (a*x+b*y)) by
    rw [h.slice_area ht] at harea
    have hh := le_of_mul_le_mul_right harea h.pos
    nlinarith
  rcases (radius_nonneg g x).eq_or_lt with h0|hr
  · obtain ⟨u,hu⟩ := h.slice_ne hx
    have sub : dilate (slice g y) u b ⊆ slice g (a*x+b*y) := by
      rintro _ ⟨v,hv,rfl⟩
      rw [hom,show 1-b=a by linarith,add_comm (b • v)]
      exact hm _ hu _ hv
    have he : area (dilate (slice g y) u b) ≤ area (slice g (a*x+b*y)) :=
      measureReal_mono sub hc.measure_lt_top.ne
    rw [area_dilate,h.slice_area hy.1] at he
    rw [← h0]
    linarith only [he]
  rcases (radius_nonneg g y).eq_or_lt with h0|hs
  · obtain ⟨v,hv⟩ := h.slice_ne hy
    have sub : dilate (slice g x) v a ⊆ slice g (a*x+b*y) := by
      rintro _ ⟨u,hu,rfl⟩
      rw [hom,show 1-a=b by linarith]
      exact hm _ hu _ hv
    have he : area (dilate (slice g x) v a) ≤ area (slice g (a*x+b*y)) :=
      measureReal_mono sub hc.measure_lt_top.ne
    rw [area_dilate,h.slice_area hx.1] at he
    rw [← h0]
    linarith only [he]
  exact normalized_bound (h.slice_body hx.1 hr) (h.slice_body hy.1 hs)
    hc (h.slice_convex ht) ha hb hr hs (h.slice_area hx.1) (h.slice_area hy.1) hm

end Shape
end Planar.Geometry
