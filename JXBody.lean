import PlaneSegment
import CapGeometry

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Geometry

variable {g : Plane → ℝ} {r : ℝ}

/-- Closed solid under the normalized shape, with the support closure as the base. -/
def solid (g : Plane → ℝ) : Set (Plane × ℝ) :=
  (closure (positive g) ×ˢ (Icc 0 1)) ∩ {p | p.2 ≤ g p.1}

theorem solid_compact (h : Shape g) : IsCompact (solid g) :=
  (h.compact.prod isCompact_Icc).inter_right (by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨v,hv,ht⟩ := exists_between (not_le.mp (show ¬ p.2 ≤ g p.1 from hp))
    apply mem_of_superset (inter_mem ((h.usc.isOpen_preimage v).preimage continuous_fst
      |>.mem_nhds (show p ∈ Prod.fst ⁻¹' (g ⁻¹' Iio v) from hv))
      ((isOpen_lt continuous_const continuous_snd).mem_nhds
        (show p ∈ {q : Plane × ℝ | v < q.2} from ht)))
    exact fun q hq => not_le.mpr (lt_trans (show g q.1 < v from hq.1) hq.2))

theorem solid_iff (h : Shape g) (p : Plane) (t : ℝ) :
    (p,t) ∈ solid g ↔ t ∈ Icc (0:ℝ) 1 ∧ p ∈ slice g t := by
  constructor
  · rintro ⟨⟨hp,ht⟩,htp⟩
    change t ∈ Icc (0:ℝ) 1 at ht
    refine ⟨ht,?_⟩
    rcases ht.1.eq_or_lt with he|ht'
    · rwa [← he,slice_zero]
    exact (slice_pos g ht').symm ▸ (show p ∈ level g t from htp)
  · rintro ⟨ht,hp⟩
    refine ⟨⟨?_,ht⟩,?_⟩
    · rw [← slice_zero]
      exact slice_nest le_rfl ht.1 hp
    change t ≤ g p
    rcases ht.1.eq_or_lt with he|ht'
    · exact he ▸ h.nonneg p
    rw [slice_pos _ ht'] at hp
    exact hp

theorem solid_convex (h : Shape g) : Convex ℝ (solid g) := by
  rintro ⟨p,x⟩ hp ⟨q,y⟩ hq a b ha hb hab
  obtain ⟨hx,hu⟩ := (solid_iff h _ _).mp hp
  obtain ⟨hy,hv⟩ := (solid_iff h _ _).mp hq
  exact (solid_iff h (a • p + b • q) (a*x+b*y)).mpr
    ⟨(convex_Icc _ _) hx hy ha hb hab,h.slice_mix hx.1 hy.1 ha hb hab p hu q hv⟩

abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)

/-- Rescale all horizontal sections by one common factor before replacing
each by the centered Euclidean disk of equal area. -/
def horizontal (g : Plane → ℝ) : ℝ :=
  Real.sqrt (Cap.V 2 / area (closure (positive g)))

theorem schwarz_sections (h : Shape g)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-(1-r)*t)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 < horizontal g ∧
    ∀ R : ℝ, 0 ≤ R →
      (area (dilate {p | (p,t) ∈ solid g} 0 (horizontal g)) =
        volume.real (Metric.closedBall (0:DiskPlane) R) ↔ R = 1-(1-r)*t) := by
  have hp := div_pos (Cap.V_pos 2) h.pos
  have hs : {p | (p,t) ∈ solid g} = slice g t := by
    ext p
    simp only [mem_setOf_eq,solid_iff h,ht,true_and]
  have hr := h.extend (f:=fun t => 1-(1-r)*t) (by ring) (by fun_prop) he t ht
  change radius g t = 1-(1-r)*t at hr
  refine ⟨Real.sqrt_pos.mpr hp,?_⟩
  intro R hR
  rw [hs,area_dilate,h.slice_area ht.1,horizontal,Real.sq_sqrt hp.le,
    Measure.addHaar_real_closedBall _ _ hR,finrank_euclideanSpace_fin]
  change _ = R ^ 2 * Cap.V 2 ↔ _
  rw [show Cap.V 2 / area (closure (positive g)) *
        (radius g t ^ 2 * area (closure (positive g))) = radius g t ^ 2 * Cap.V 2 from by
        field_simp [h.pos.ne']; ring, mul_left_inj' (Cap.V_pos 2).ne', ← hr]
  constructor
  · intro hsq
    nlinarith [Shape.radius_nonneg g t]
  · rintro rfl
    rfl

end Planar.JX
