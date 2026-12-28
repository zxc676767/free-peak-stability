import PlaneRigidity
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Semicontinuous

/-! Plane bodies, homotheties, and the normalized level-radius conventions. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Geometry

def hom (z : Plane) (r : ℝ) (x : Plane) := r • x + (1-r) • z
def dilate (K : Set Plane) (z : Plane) (r : ℝ) := hom z r '' K
def positive (g : Plane → ℝ) := {x | 0 < g x}
def level (g : Plane → ℝ) (t : ℝ) := {x | t ≤ g x}
def radius (g : Plane → ℝ) (t : ℝ) :=
  if t = 0 then 1 else Real.sqrt (area (level g t) / area (closure (positive g)))

structure Shape (g : Plane → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  upper : ∀ x, g x ≤ 1
  peak : ∃ x, g x = 1
  usc : UpperSemicontinuous g
  concave : ConcaveOn ℝ (positive g) g
  compact : IsCompact (closure (positive g))
  pos : 0 < area (closure (positive g))

variable {K : Set Plane} {g : Plane → ℝ} {z : Plane} {r t : ℝ}

theorem hom_eq (z : Plane) (r : ℝ) : hom z r = AffineMap.homothety z r := by
  ext x <;> simp [hom,AffineMap.homothety_apply] <;> ring

theorem hom_comp (z : Plane) (r t : ℝ) (x : Plane) :
    hom z r (hom z t x) = hom z (r*t) x := by
  ext <;> simp [hom] <;> ring

@[simp] theorem hom_one (z x : Plane) : hom z 1 x = x := by simp [hom]
@[simp] theorem hom_zero (z x : Plane) : hom z 0 x = z := by simp [hom]
@[simp] theorem hom_same (z : Plane) (r : ℝ) : hom z r z = z :=
  Convex.combo_self (by ring) _
@[simp] theorem dilate_one (K : Set Plane) (z : Plane) : dilate K z 1 = K := by
  simp [dilate,show hom z 1 = id from funext (hom_one z)]

theorem dilate_zero (h : K.Nonempty) (z : Plane) : dilate K z 0 = {z} := by
  rw [dilate,show hom z 0 = fun _ => z from funext (hom_zero z)]
  exact h.image_const _

theorem dilate_compact (h : IsCompact K) (z : Plane) (r : ℝ) :
    IsCompact (dilate K z r) :=
  h.image (show Continuous (hom z r) by unfold hom; fun_prop)

theorem dilate_convex (h : Convex ℝ K) (z : Plane) (r : ℝ) :
    Convex ℝ (dilate K z r) := by
  rw [dilate,hom_eq]
  exact h.affine_image _

theorem area_dilate (K : Set Plane) (z : Plane) (r : ℝ) :
    area (dilate K z r) = r^2 * area K := by
  have hd : Module.finrank ℝ Plane = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  rw [area,area,dilate,hom_eq,Measure.real,Measure.real,
    Measure.addHaar_image_homothety volume z r K,hd,abs_of_nonneg (sq_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem Body.dilate (h : Body K) (z : Plane) (hr : 0 < r) :
    Body (Geometry.dilate K z r) :=
  ⟨dilate_compact h.compact _ _,dilate_convex h.convex _ _,
    by rw [area_dilate]; exact mul_pos (sq_pos_of_pos hr) h.pos⟩

theorem hom_mem (h : Convex ℝ K) (hz : z ∈ K) (hr : r ∈ Icc (0:ℝ) 1)
    {x : Plane} (hx : x ∈ K) : hom z r x ∈ K :=
  h hx hz hr.1 (sub_nonneg.mpr hr.2) (by ring)

theorem dilate_mono (h : Convex ℝ K) (hz : z ∈ K) (hr : 0 ≤ r) (ht : r ≤ t) :
    dilate K z r ⊆ dilate K z t := by
  rcases eq_or_lt_of_le (hr.trans ht) with h0|h0
  · have hr0 := le_antisymm (ht.trans_eq h0.symm) hr
    rw [hr0,← h0]
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,hom_mem h hz ⟨div_nonneg hr h0.le,(div_le_one h0).mpr ht⟩ hx,?_⟩
  rw [hom_comp,mul_div_cancel₀ _ h0.ne']

theorem area_closure (h : Convex ℝ K) : area K = area (closure K) := by
  apply measureReal_congr
  apply ae_iff.mpr
  apply measure_mono_null _ (h.addHaar_frontier volume)
  intro x hx
  change ¬ ((x ∈ K) = (x ∈ closure K)) at hx
  refine ⟨?_,?_⟩
  · by_contra hn
    exact hx (propext ⟨fun h => subset_closure h,fun h => (hn h).elim⟩)
  · exact fun hi => hx (propext ⟨fun h => subset_closure h,fun _ => interior_subset hi⟩)

theorem Shape.body (h : Shape g) : Body (closure (positive g)) :=
  ⟨h.compact,h.concave.1.closure,h.pos⟩

theorem Shape.area_positive (h : Shape g) :
    area (positive g) = area (closure (positive g)) := area_closure h.concave.1

theorem Shape.radius_sq (h : Shape g) (ht : 0 < t) :
    radius g t ^ 2 = area (level g t) / area (closure (positive g)) := by
  rw [radius,if_neg ht.ne']
  exact Real.sq_sqrt (div_nonneg measureReal_nonneg h.pos.le)

theorem level_sub (g : Plane → ℝ) (ht : 0 < t) : level g t ⊆ positive g :=
  fun _ hx => ht.trans_le hx

theorem Shape.level_compact (h : Shape g) (ht : 0 < t) : IsCompact (level g t) :=
  h.compact.of_isClosed_subset (h.usc.isClosed_preimage t) ((level_sub g ht).trans subset_closure)

theorem Shape.level_convex (h : Shape g) (ht : 0 < t) : Convex ℝ (level g t) := by
  intro x hx y hy a b ha hb hab
  apply le_trans _ (h.concave.2 (level_sub g ht hx) (level_sub g ht hy) ha hb hab)
  have hu := add_le_add (mul_le_mul_of_nonneg_left (show t ≤ g x from hx) ha)
    (mul_le_mul_of_nonneg_left (show t ≤ g y from hy) hb)
  rwa [← add_mul,hab,one_mul] at hu

end Planar.Geometry
