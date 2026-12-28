import MinusBase
import DensityExtrema

/-! Normalized gauge extremizers, including every boundary center.
At zero gap the attainable set is the singleton {0}. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry

variable {s q r H a c : ℝ} {K : Set Plane} {z : Plane} {f : Plane → ℝ}

def MinusFamily (s a c : ℝ) (f : Plane → ℝ) : Prop :=
  ∃ K, Body K ∧ ∃ z ∈ K, f = fromShape s (gaugeHeight K z a c)

theorem minus_realize (h : MinCandidate q r H a c) (hs : 0 < s)
    (hk : Body K) (hz : z ∈ K) :
    let f := fromShape s (gaugeHeight K z a c)
    Admissible s q r H f ∧ closure (positive f) = K ∧
      ∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = bent a c t := by
  obtain ⟨hg,he,hb⟩ := gaugeHeight_shape hk hz
    (show a ∈ Ico (0:ℝ) 1 from ⟨h.knot.1.le,h.knot.2⟩) h.slope h.cap
  dsimp only
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      densityRadius s (fromShape s (gaugeHeight K z a c)) t = bent a c t := by
    rw [densityRadius,hg.to_from hs,bent,hb t ht]
  refine ⟨⟨hg.fromShape_density hs,h.dataPair.transfer (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)⟩,
    ?_,hd⟩
  rw [hg.fromShape_support hs,he]

theorem minus_equality (h : MinCandidate q r H a c) (hs : 0 < s)
    (hq : 0 < q) (hf : Admissible s q r H f) :
    (radiusW (densityRadius s f) q = radiusW (bent a c) q ↔
      ∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = bent a c t) ∧
    (radiusW (densityRadius s f) q = radiusW (bent a c) q ↔
      ∃! z, z ∈ closure (positive f) ∧
        f = fromShape s (gaugeHeight (closure (positive f)) z a c)) := by
  have hg := hf.1.toShape_spec hs
  have he := (h.optimal hq hg.radius_spec hf.2).2
  have hi : a ∈ Ico (0:ℝ) 1 := ⟨h.knot.1.le,h.knot.2⟩
  refine ⟨he.trans ⟨?_,fun e t ht => e t ⟨ht.1.le,ht.2.le⟩⟩,
    he.trans (hf.1.gauge_iff hs hi h.slope h.cap)⟩
  exact fun e => hg.extend (bent_radius h.knot h.slope h.cap).initial
    (by unfold bent;fun_prop) e

theorem minus_family_iff (h : MinCandidate q r H a c) (hs : 0 < s)
    (hq : 0 < q) :
    Admissible s q r H f ∧ radiusW (densityRadius s f) q = radiusW (bent a c) q ↔
      MinusFamily s a c f := by
  constructor
  · rintro ⟨hf,hw⟩
    obtain ⟨z,⟨hz,he⟩,_⟩ := (minus_equality h hs hq hf).2.mp hw
    exact ⟨_,hf.1.core hs,z,hz,he⟩
  · rintro ⟨K,hk,z,hz,rfl⟩
    obtain ⟨hf,_,he⟩ := minus_realize h hs hk hz
    exact ⟨hf,(minus_equality h hs hq hf).1.mpr he⟩

theorem minus_minimum (h : MinCandidate q r H a c) (hs : 0 < s) (hq : 0 < q) :
    IsLeast (attainableW s q r H) (radiusW (bent a c) q) := by
  constructor
  · obtain ⟨z,hz⟩ := unit_ball_body.nonempty
    exact ⟨_,(minus_family_iff h hs hq).mpr ⟨_,unit_ball_body,z,hz,rfl⟩⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (h.optimal hq (hf.1.toShape_spec hs).radius_spec hf.2).1


theorem radius_zero_pair {D : ℝ → ℝ} (hd : Radius D) (hq : 0 < q)
    (h : Prescribed D q r 0) :
    (∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-r)*t) ∧ radiusW D q = 0 := by
  obtain ⟨μ,hμ,hS,he⟩ := hd.law
  obtain ⟨eH,eW⟩ := radius_moments hS he hq
  have hend := (momH_eq_zero_iff hS hq).mp (eH.symm.trans h.2)
  have hr := (mStar_eq hS he hq).symm.trans h.1
  refine ⟨fun t ht => ?_,eW.trans (endpoints_zero hS hq hend)⟩
  rw [he t ht,(endpoints_iff_const hS hq).mp hend t ht,hr,mul_comm t]

theorem minus_zero (hs : 0 < s) (hq : 0 < q) (hr : r ∈ Icc (0:ℝ) 1) :
    attainableW s q r 0 = {0} ∧
    (∀ f, Admissible s q r 0 f ∧ radiusW (densityRadius s f) q = 0 ↔
      SDensity s f ∧ AffineDensity s f r) := by
  have he (f : Plane → ℝ) (hf : Admissible s q r 0 f) :=
    radius_zero_pair (hf.1.toShape_spec hs).radius_spec hq hf.2
  constructor
  · ext w
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact (he f hf).2
    · rintro (rfl : w = 0)
      obtain ⟨z,hz⟩ := unit_ball_body.nonempty
      obtain ⟨hf,ha⟩ := affine_density_attains hs unit_ball_body hz hr
      have hu : Admissible s q r 0 (affineDensity s (Metric.closedBall 0 1) z r) :=
        ⟨hf,(ha q hq).1,by rw [radiusH,(ha q hq).1,(ha _ (by linarith : 0 < q+1)).1,sub_self]⟩
      exact ⟨_,hu,(he _ hu).2⟩
  · intro f
    constructor
    · rintro ⟨hf,_⟩
      exact ⟨hf.1,(hf.1.affine_iff hs hr).mp (he f hf).1⟩
    · rintro ⟨hf,ha⟩
      have e := (hf.affine_iff hs hr).mpr ha
      have hmass (v : ℝ) (hv : 0 < v) : mStar (densityRadius s f) v = r := by
        letI := endpoint_prob hr
        rw [mStar_eq (endpoint_support r) (fun t ht => by
          rw [e t ht,endpoint_cdf hr t ht,mul_comm t]) hv,(endpoint_eq hr hv).1]
      have hu : Admissible s q r 0 f :=
        ⟨hf,hmass q hq,by rw [radiusH,hmass q hq,hmass _ (by linarith : 0 < q+1),sub_self]⟩
      exact ⟨hu,(he f hu).2⟩

end Planar.Geometry
