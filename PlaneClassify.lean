import PlaneSegment

/-! The complete level sets of affine, flat and single-knot equality profiles.
The same center works at every height, including the top. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Geometry.Shape

variable {g : Plane → ℝ} {u c r : ℝ} (h : Shape g)
include h

theorem classify (hu : u ∈ Ico (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-u) ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-c*max (t-u) 0) :
    ∃! z, z ∈ closure (positive g) ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      level g t = dilate (closure (positive g)) z (1-c*max (t-u) 0) := by
  have he' := h.extend (f := fun t => 1-c*max (t-u) 0)
    (by dsimp only; rw [max_eq_right (sub_nonpos.mpr hu.1),mul_zero,sub_zero]) (by fun_prop) he
  dsimp only at he'
  have h₀ := sub_pos.mpr hu.2
  have hr : 1-c*(1-u) ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hb,sub_lt_self _ (mul_pos hc h₀)⟩
  have hu' : radius g u = 1 := by simp [he' _ ⟨hu.1,hu.2.le⟩]
  have hs := h.flat_slice ⟨hu.1,hu.2.le⟩ hu'
  have eq (t : ℝ) (ht : u ≤ t) :
      1 - (1-(1-c*(1-u)))*((t-u)/(1-u)) = 1-c*max (t-u) 0 := by
    rw [sub_sub_cancel,max_eq_left (sub_nonneg.mpr ht)]
    field_simp
    ring
  have hseg (t : ℝ) (ht : t ∈ Icc u 1) :
      radius g t = radius g u * (1-(1-(1-c*(1-u)))*((t-u)/(1-u))) := by
    rw [hu',one_mul,eq t ht.1,he' t ⟨hu.1.trans ht.1,ht.2⟩]
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := h.segment hu.1 hu.2 le_rfl hr hseg
  rw [hs] at hz hz'
  have law (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      level g t = dilate (closure (positive g)) z (1-c*max (t-u) 0) := by
    rw [← slice_pos g ht.1]
    rcases le_total u t with htu|htu
    · rw [hz' t ⟨htu,ht.2⟩,eq t htu]
    · have ht' : radius g t = 1 := by
        rw [he' _ ⟨ht.1.le,ht.2⟩,max_eq_right (sub_nonpos.mpr htu),mul_zero,sub_zero]
      rw [h.flat_slice ⟨ht.1.le,ht.2⟩ ht',max_eq_right (sub_nonpos.mpr htu),
        mul_zero,sub_zero,dilate_one]
  refine ⟨z,⟨hz,law⟩,?_⟩
  rintro y ⟨_,hy⟩
  have ht : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have heq := (hy 1 ht).symm.trans (law 1 ht)
  rw [max_eq_left h₀.le] at heq
  exact h.body.center_unique hr heq

theorem classify_affine (hr : r ∈ Ico (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-(1-r)*t) :
    ∃! z, z ∈ closure (positive g) ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      level g t = dilate (closure (positive g)) z (1-(1-r)*t) := by
  have hb : (1-r)*(1-0) ≤ 1 := by linarith [hr.1]
  have hf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      radius g t = 1-(1-r)*max (t-0) 0 := by
    rw [he t ht,sub_zero,max_eq_left ht.1.le]
  obtain ⟨z,⟨hz,he'⟩,hu⟩ := h.classify (left_mem_Ico.mpr zero_lt_one) (sub_pos.mpr hr.2) hb hf
  refine ⟨z,⟨hz,fun t ht => ?_⟩,?_⟩
  · rw [he' t ht,sub_zero,max_eq_left ht.1.le]
  · rintro y ⟨hy,hy'⟩
    exact hu y ⟨hy,fun t ht => by rw [sub_zero,max_eq_left ht.1.le,hy' t ht]⟩

theorem classify_uniform (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1) :
    g = (closure (positive g)).indicator (fun _ => 1) := by
  have hi := h.extend (f:=fun _ => 1) rfl continuousAt_const he
  have htop := h.flat_slice (right_mem_Icc.mpr zero_le_one)
    (hi 1 (right_mem_Icc.mpr zero_le_one))
  rw [slice_pos g zero_lt_one] at htop
  ext x
  by_cases hx : x ∈ closure (positive g)
  · rw [indicator_of_mem hx]
    exact le_antisymm (h.upper _) (show x ∈ level g 1 by rwa [htop])
  · rw [indicator_of_not_mem hx]
    exact le_antisymm (not_lt.mp fun hpos => hx (subset_closure (show x ∈ positive g from hpos)))
      (h.nonneg x)

theorem uniform_iff :
    (∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1) ↔
      g = (closure (positive g)).indicator (fun _ => 1) := by
  refine ⟨h.classify_uniform,?_⟩
  intro he t ht
  have e : level g t = closure (positive g) := by
    refine Subset.antisymm ((level_sub _ ht.1).trans subset_closure) ?_
    intro x hx
    change t ≤ g x
    rw [congrFun he x,indicator_of_mem hx]
    exact ht.2.le
  rw [radius,if_neg ht.1.ne',e,div_self h.pos.ne',Real.sqrt_one]

end Planar.Geometry.Shape
