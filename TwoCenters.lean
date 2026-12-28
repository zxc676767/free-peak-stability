import TwoSegments
import TwoTower
import PlaneGauge
import DensityOptimum

/-! Equivalence with the complete family of extremal densities for (8.9).
The center of the lower segment and the peak need not coincide. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta Compare

def TwoCenters (s p b : ℝ) (f : Plane → ℝ) : Prop :=
  ∃ K : Set Plane, Body K ∧ ∃ z ∈ K, ∃ y ∈ early K z p 1,
    f = fromShape s (roof (joined K z y p b))

variable {K : Set Plane} {z y : Plane} {p b q s r H : ℝ} {f g : Plane → ℝ}

theorem Shape.joined_eq (h : Shape g) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ J)
    (he : ∀ t ∈ J, radius g t = Dplus p b t) :
    let K := closure (positive g)
    ∃ z ∈ K, ∃ y ∈ early K z p 1, g = roof (joined K z y p b) := by
  obtain ⟨z,hz,y,hy,hl,hr⟩ := h.two_segments hp hb he
  have hy' : y ∈ early (closure (positive g)) z p 1 := by simpa only [early,mul_one] using hy
  have hh := joined_tower h.body hz hp hb hy'
  refine ⟨z,hz,y,hy',levels_determine (fun x => ⟨h.nonneg x,h.upper x⟩) hh.roof_mem ?_⟩
  intro t ht
  rw [hh.levels ht,← slice_pos _ ht.1]
  rcases le_total t b with ht'|ht'
  · rw [joined_left h.body hz hp hb hy' ⟨ht.1.le,ht'⟩]
    exact hl t ⟨ht.1.le,ht'⟩
  · rw [joined_right h.body hz hp hb hy' ⟨ht',ht.2⟩]
    exact hr t ⟨ht',ht.2⟩

theorem two_centers_iff (hs : 0 < s) (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ J) :
    TwoCenters s p b f ↔ SDensity s f ∧ ∀ t ∈ J, densityRadius s f t = Dplus p b t := by
  constructor
  · rintro ⟨K,hk,z,hz,y,hy,rfl⟩
    have h := (joined_tower hk hz hp hb hy).shape
    refine ⟨h.fromShape_density hs,fun t ht => ?_⟩
    rw [densityRadius,h.to_from hs,joined_radius hk hz hp hb hy t ⟨ht.1.le,ht.2.le⟩]
  · rintro ⟨hf,he⟩
    have hg := hf.toShape_spec hs
    obtain ⟨z,hz,y,hy,hg'⟩ := hg.joined_eq hp hb he
    exact ⟨_,hg.body,z,hz,y,hy,by rw [← hg',hf.from_to hs]⟩

theorem two_centers_optimal (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (c : Candidate q r H p b) :
    (Admissible s q r H f ∧ detAt (densityP s f) q = detAt (Delta.shape p b) q ↔
      TwoCenters s p b f) ∧
    (Admissible s q r H f ∧ radiusW (densityRadius s f) q = radiusW (Dplus p b) q ↔
      TwoCenters s p b f) := by
  rw [two_centers_iff hs c.initial c.knot]
  have a (hf : SDensity s f) (he : ∀ t ∈ J, densityRadius s f t = Dplus p b t) :
      Admissible s q r H f := ⟨hf,c.dataPair.transfer he⟩
  exact ⟨⟨fun h => ⟨h.1.1,(density_optimal hs hq hu c h.1).2.1.mp h.2⟩,fun h =>
    ⟨a h.1 h.2,(density_optimal hs hq hu c (a h.1 h.2)).2.1.mpr h.2⟩⟩,
    ⟨fun h => ⟨h.1.1,(density_optimal hs hq hu c h.1).2.2.2.mp h.2⟩,fun h =>
    ⟨a h.1 h.2,(density_optimal hs hq hu c (a h.1 h.2)).2.2.2.mpr h.2⟩⟩⟩

end Planar.Geometry
