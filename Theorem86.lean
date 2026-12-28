import DensityEquality
import PaperFamily
import Counterexample
import PlaneCurvature

/-! Direct statements of both cases of the two-constraint theorem, with
the class of *densities*, the parameter equation and all equality models.
The one-constraint and auxiliary classifications are in DensityEquality. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta Compare
variable {s q r H : ℝ} {f : Plane → ℝ}

theorem zero_density_iff (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    Admissible s q r 0 f ↔ SDensity s f ∧ AffineDensity s f r := by
  constructor
  · intro hf
    exact ⟨hf.1,(hf.1.affine_iff hs hr).mp (density_zero_pair hs hq hu hf).1⟩
  · rintro ⟨hf,he⟩
    have h := (hf.affine_iff hs hr).mpr he
    obtain ⟨hm,hd⟩ := (hf.sharp_fixed hs hq hu hr).mpr h
    refine ⟨hf,hm,?_⟩
    rw [← hm] at hd
    rw [radiusH,(hf.propagate85 hs hq hu hd _ (show 0 < q+1 by linarith)).1,sub_self]

theorem SDensity.stronger88 (hf : SDensity s f) (hs : 0 < s)
    (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < mStar (densityRadius s f) q) :
    let r := mStar (densityRadius s f) q
    let H := radiusH (densityRadius s f) q
    sharpR q r + gain q r H + q^2*(1+q)*H^2/r ≤ detAt (densityP s f) q := by
  have h := hf.toShape_spec hs
  letI := h.height_prob
  exact h.profile.stronger88 hq hu hr

/-- Theorem 8.6, positive gap. The minimum and maximum, uniqueness of
the matching knot, and necessary and sufficient conditions on densities
are conclusions of one theorem. -/
theorem theorem86 (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hh : 0 < H) (feasible : ∃ f, Admissible s q r H f) :
    0 < r ∧ ∃ p b, p ∈ Ico (0:ℝ) 1 ∧ b ∈ Ioo (0:ℝ) 1 ∧ p = 1-r/pureMoment q b ∧
      (∀ a ∈ Ioo (0:ℝ) 1,
        (H/r = (∫ t in a..(1:ℝ), (1-t)*t^(q-2))/(∫ t in a..(1:ℝ), t^(q-2)) ↔ a = b)) ∧
      IsLeast (attainableDelta s q r H) (detAt (Delta.shape p b) q) ∧
      IsGreatest (attainableW s q r H) (radiusW (Dplus p b) q) ∧
      sharpR q r + gain q r H < detAt (Delta.shape p b) q ∧
      (∀ f, Admissible s q r H f →
        (detAt (densityP s f) q = detAt (Delta.shape p b) q ↔
          ∀ t ∈ J, densityRadius s f t = Dplus p b t) ∧
        (radiusW (densityRadius s f) q = radiusW (Dplus p b) q ↔
          ∀ t ∈ J, densityRadius s f t = Dplus p b t)) ∧
      (∀ f, (Admissible s q r H f ∧ detAt (densityP s f) q = detAt (Delta.shape p b) q ↔
        PaperFamily s p b f) ∧
        (Admissible s q r H f ∧ radiusW (densityRadius s f) q = radiusW (Dplus p b) q ↔
          PaperFamily s p b f)) := by
  obtain ⟨p,b,c,hmin,hmax,hstrict,heq⟩ := density_extrema hs hq hu hh feasible
  have hr := mul_pos (sub_pos.mpr c.initial.2) (pureMoment_pos q c.knot)
  rw [← Dplus_scale p c.knot hq,c.dataPair.1] at hr
  obtain ⟨hp,hb⟩ := c.formulas hq
  refine ⟨hr,p,b,c.initial,c.knot,hp,?_,hmin,hmax,hstrict,heq,
    fun _ => paper_family_optimal hs hq hu c⟩
  intro a ha
  constructor
  · intro he
    rw [tailRatio_complement q ha] at he
    rw [tailRatio_complement q c.knot] at hb
    exact (tailRatio_strict q).injOn ha c.knot (by linarith only [he,hb])
  · rintro rfl
    exact hb

end Planar.Geometry
