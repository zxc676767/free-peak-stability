import PRBody
import DimensionPeak
import Mathlib.Analysis.Convex.Continuous

/-! All inner slices have positive volume. Hence the lower-dimensional
inequality gives continuity of the slice volumes on the open projection.
The zero-dimensional case is included. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}

theorem Body.section_transport (h : Body K) (hy : 0 < height K y)
    (ht : t ∈ Prod.fst '' K) (ha : 0 < a) (hau : a ≤ 1) :
    0 < height K (a*y+(1-a)*t) := by
  obtain ⟨⟨u,z⟩,hz,he⟩ := ht
  change u = t at he
  subst u
  have hd : dilate (slice K y) z a ⊆ slice K (a*y+(1-a)*t) := by
    rintro _ ⟨v,hv,rfl⟩
    exact h.convex (show (y,v) ∈ K from hv) hz ha.le (sub_nonneg.mpr hau) (by ring)
  have hp : 0 < area (dilate (slice K y) z a) := by
    rw [area_dilate _ _ ha.le]
    exact mul_pos (pow_pos ha _) hy
  exact hp.trans_le (measureReal_mono (μ:=volume) hd
    (slice_compact h.compact _).measure_lt_top.ne)

theorem Body.height_pos (h : Body K) (hx : x ∈ Ioo (left K) (right K)) :
    0 < height K x := by
  obtain ⟨y,hy⟩ : ∃ y, 0 < height K y := by
    by_contra! hz
    have he : height K = (fun _ => 0) := funext fun _ =>
      le_antisymm (hz _) measureReal_nonneg
    have hp := h.pos
    rw [← (height_integral h.compact).2.2,he,integral_zero] at hp
    exact lt_irrefl _ hp
  rcases le_total x y with he|he
  · have h₁ := sub_pos.mpr hx.1
    have h₂ := sub_pos.mpr (hx.1.trans_le he)
    have ha := div_pos h₁ h₂
    have hu := (div_le_one h₂).mpr (sub_le_sub_right he (left K))
    have hh := h.section_transport hy h.left_mem ha hu
    have eq : (x-left K)/(y-left K)*y+(1-(x-left K)/(y-left K))*left K = x := by
      field_simp
      ring
    rwa [eq] at hh
  · have h₁ := sub_pos.mpr hx.2
    have h₂ := sub_pos.mpr (he.trans_lt hx.2)
    have ha := div_pos h₁ h₂
    have hu := (div_le_one h₂).mpr (sub_le_sub_left he (right K))
    have hh := h.section_transport hy h.right_mem ha hu
    have eq : (right K-x)/(right K-y)*y+(1-(right K-x)/(right K-y))*right K = x := by
      field_simp
      ring
    rwa [eq] at hh

theorem Body.height0 {K : Set (Split 0)} (h : Body K) (hx : x ∈ Ioo (left K) (right K)) :
    height K x = volume.real (univ : Set (Space 0)) := by
  obtain ⟨⟨u,z⟩,hz,he⟩ := (show x ∈ Prod.fst '' K by rw [h.projection]; exact ⟨hx.1.le,hx.2.le⟩)
  change u = x at he
  subst u
  have hf : slice K x = univ := by
    apply eq_univ_of_forall
    intro v
    have e : v = z := by ext i; exact Fin.elim0 i
    exact e.symm ▸ (show z ∈ slice K x from hz)
  rw [height,hf]

theorem Body.section_concave (h : Body K) (hn : 0 < n) :
    ConcaveOn ℝ (Ioo (left K) (right K)) (fun x => (height K x)^(1/(n:ℝ))) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb he
  exact ND.bm hn (slice_compact h.compact x) (slice_compact h.compact y)
    (slice_compact h.compact (a*x+b*y)) (slice_convex h.convex x) (slice_convex h.convex y)
    (slice_convex h.convex _) (h.height_pos hx) (h.height_pos hy) ha hb he
    (fun u hu v hv => h.convex (show (x,u) ∈ K from hu) (show (y,v) ∈ K from hv) ha hb he)

theorem Body.height_continuous (h : Body K) :
    ContinuousOn (height K) (Ioo (left K) (right K)) := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    exact continuousOn_const.congr (fun _ hx => h.height0 hx)
  have hc : ContinuousOn (fun x => (height K x)^(1/(n:ℝ))) (Ioo (left K) (right K)) := by
    simpa only [isOpen_Ioo.interior_eq] using (h.section_concave hn).continuousOn_interior
  refine (hc.pow n).congr ?_
  intro x hx
  dsimp
  rw [one_div,Real.rpow_inv_natCast_pow (h.height_pos hx).le hn.ne']

end Planar.PR