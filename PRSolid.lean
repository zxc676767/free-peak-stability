import PRHom
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Closed convex bodies in Euclidean space. Volume monotonicity is strict
under proper inclusion. A homothety contracting a body into itself has
a unique center in the body. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension
variable {n : ℕ} {K S : Set (Space n)} {r : ℝ}

structure Solid (K : Set (Space n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  pos : 0 < volume.real K

theorem Solid.nonempty (h : Solid K) : K.Nonempty := by
  by_contra hn
  have hp := h.pos
  simp [not_nonempty_iff_eq_empty.mp hn] at hp

theorem Solid.interior_nonempty (h : Solid K) : (interior K).Nonempty := by
  by_contra hn
  have he := h.convex.addHaar_frontier volume
  rw [frontier,h.compact.isClosed.closure_eq,not_nonempty_iff_eq_empty.mp hn,diff_empty] at he
  have hp := h.pos
  simp [Measure.real,he] at hp

theorem Solid.eq_of_subset (h : Solid S) (hk : IsCompact K) (hsub : K ⊆ S)
    (he : volume.real S ≤ volume.real K) : S = K := by
  have hz : volume (S \ K) = 0 := by
    rw [measure_diff hsub hk.measurableSet.nullMeasurableSet hk.measure_lt_top.ne,
      tsub_eq_zero_iff_le]
    exact (ENNReal.toReal_le_toReal h.compact.measure_lt_top.ne hk.measure_lt_top.ne).mp he
  have hi : interior S ⊆ K := by
    intro x hx
    by_contra hn
    have p := (isOpen_interior.sdiff hk.isClosed).measure_pos volume (show
      (interior S \ K).Nonempty from ⟨x,hx,hn⟩)
    exact p.ne' (measure_mono_null (diff_subset_diff_left interior_subset) hz)
  apply Subset.antisymm _ hsub
  have hcl := closure_minimal hi hk.isClosed
  rwa [h.convex.closure_interior_eq_closure_of_nonempty_interior h.interior_nonempty,
    h.compact.isClosed.closure_eq] at hcl

theorem Solid.center_mem (h : Solid K) {z : Space n} (hr : r < 1)
    (hs : dilate K z r ⊆ K) : z ∈ K := by
  by_contra hz
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed h.convex h.compact.isClosed hz
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMinOn h.nonempty f.continuous.continuousOn
  have e : f x ≤ f (hom z r x) := hm (hs (mem_image_of_mem _ hx))
  rw [hom,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  linarith only [e,mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hf.trans (hu x hx)))]

theorem Solid.center_unique (h : Solid K) {z w : Space n} (hr : r ∈ Ico (0:ℝ) 1)
    (he : dilate K z r = dilate K w r) : z = w := by
  by_contra hn
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_point hn
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMinOn h.nonempty f.continuous.continuousOn
  have hx' : hom z r x ∈ dilate K w r := he ▸ mem_image_of_mem _ hx
  obtain ⟨y,hy,ey⟩ := hx'
  have e := congrArg f ey
  simp only [hom,map_add,map_smul,smul_eq_mul] at e
  linarith only [e,mul_lt_mul_of_pos_left hf (sub_pos.mpr hr.2),
    mul_le_mul_of_nonneg_left (show f x ≤ f y from hm hy) hr.1]


end Planar.PR
