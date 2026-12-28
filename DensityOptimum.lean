import Optimum
import PlaneReverse
import PlaneRadius
import PlaneTower

/-! Equation (8.9) on the original class of upper semicontinuous s-concave densities. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta Compare

def densityP (s : ℝ) (f : Plane → ℝ) := P (heightLaw (toShape s f))
def densityRadius (s : ℝ) (f : Plane → ℝ) := radius (toShape s f)
def Admissible (s q r H : ℝ) (f : Plane → ℝ) : Prop :=
  SDensity s f ∧ Prescribed (densityRadius s f) q r H

variable {s q r H p b : ℝ} {f : Plane → ℝ}

theorem density_optimal (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (c : Candidate q r H p b) (hf : Admissible s q r H f) :
    detAt (Delta.shape p b) q ≤ detAt (densityP s f) q ∧
    (detAt (densityP s f) q = detAt (Delta.shape p b) q ↔
      ∀ t ∈ J, densityRadius s f t = Dplus p b t) ∧
    radiusW (densityRadius s f) q ≤ radiusW (Dplus p b) q ∧
    (radiusW (densityRadius s f) q = radiusW (Dplus p b) q ↔
      ∀ t ∈ J, densityRadius s f t = Dplus p b t) := by
  have h := hf.1.toShape_spec hs
  letI := h.height_prob
  exact c.optimal hq hu (h.profile_of_radius h.radius_spec) hf.2

theorem density_attains (hs : 0 < s) (c : Candidate q r H p b) :
    ∃ f, Admissible s q r H f ∧ ∀ t ∈ J, densityRadius s f t = Dplus p b t := by
  obtain ⟨g,hg,he⟩ := realize_plus c.initial c.knot
  have e (t : ℝ) (ht : t ∈ J) : densityRadius s (fromShape s g) t = Dplus p b t := by
    rw [densityRadius,hg.to_from hs, he _ ⟨ht.1.le,ht.2.le⟩]
  exact ⟨_,⟨hg.fromShape_density hs,c.dataPair.transfer e⟩,e⟩

def attainableDelta (s q r H : ℝ) : Set ℝ :=
  {d | ∃ f, Admissible s q r H f ∧ detAt (densityP s f) q = d}
def attainableW (s q r H : ℝ) : Set ℝ :=
  {w | ∃ f, Admissible s q r H f ∧ radiusW (densityRadius s f) q = w}

theorem density_extrema (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1) (hh : 0 < H)
    (feasible : ∃ f, Admissible s q r H f) :
    ∃ p b, Candidate q r H p b ∧
      IsLeast (attainableDelta s q r H) (detAt (Delta.shape p b) q) ∧
      IsGreatest (attainableW s q r H) (radiusW (Dplus p b) q) ∧
      sharpR q r + gain q r H < detAt (Delta.shape p b) q ∧
      ∀ f, Admissible s q r H f →
        (detAt (densityP s f) q = detAt (Delta.shape p b) q ↔
          ∀ t ∈ J, densityRadius s f t = Dplus p b t) ∧
        (radiusW (densityRadius s f) q = radiusW (Dplus p b) q ↔
          ∀ t ∈ J, densityRadius s f t = Dplus p b t) := by
  obtain ⟨g,hg⟩ := feasible
  obtain ⟨p,b,c⟩ := candidate_exists (hg.1.toShape_spec hs).radius_spec hg.2 hq hu hh
  obtain ⟨f,hf,he⟩ := density_attains hs c
  have hc := density_optimal hs hq hu c hf
  refine ⟨p,b,c,⟨⟨f,hf,hc.2.1.mpr he⟩,?_⟩,⟨⟨f,hf,hc.2.2.2.mpr he⟩,?_⟩,
    c.strict88 hq hu hh,fun u h => ?_⟩
  · rintro d ⟨u,h,rfl⟩
    exact (density_optimal hs hq hu c h).1
  · rintro w ⟨u,h,rfl⟩
    exact (density_optimal hs hq hu c h).2.2.1
  · exact ⟨(density_optimal hs hq hu c h).2.1,(density_optimal hs hq hu c h).2.2.2⟩

theorem density_zero_pair (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hf : Admissible s q r 0 f) :
    (∀ t ∈ J, densityRadius s f t = 1-(1-r)*t) ∧
      detAt (densityP s f) q = sharpR q r ∧ radiusW (densityRadius s f) q = 0 := by
  have h := hf.1.toShape_spec hs
  letI := h.height_prob
  exact zero_pair (h.profile_of_radius h.radius_spec) hf.2 hq hu

end Planar.Geometry
