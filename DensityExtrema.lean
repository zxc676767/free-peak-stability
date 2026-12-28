import DensityEquality

/-! Actual attainment on arbitrary planar convex bodies. This includes
boundary centers and the two endpoints of the parameter interval. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta
variable {s q r c : ℝ} {K : Set Plane} {z : Plane}

def affineDensity (s : ℝ) (K : Set Plane) (z : Plane) (r : ℝ) :=
  if r = 1 then K.indicator (fun _ => 1/area K) else fromShape s (gaugeCone K z r)

theorem affine_density_spec (hs : 0 < s) (hk : Body K) (hz : z ∈ K) (hr : r ∈ Icc (0:ℝ) 1) :
    SDensity s (affineDensity s K z r) ∧
      closure (positive (affineDensity s K z r)) = K ∧
      ∀ t ∈ Icc (0:ℝ) 1, densityRadius s (affineDensity s K z r) t = 1-(1-r)*t := by
  rcases hr.2.eq_or_lt with he|he
  · subst r
    obtain ⟨hg,hc,hd⟩ := uniform_shape hk
    rw [affineDensity,if_pos rfl,← uniform_normalized hk hs]
    refine ⟨hg.fromShape_density hs,?_,fun t ht => ?_⟩
    · rw [hg.fromShape_support hs,hc]
    · rw [densityRadius,hg.to_from hs,hd t ht]
      ring
  · obtain ⟨hg,hc,hd,_⟩ := gaugeCone_shape hk hz (show r ∈ Ico (0:ℝ) 1 from ⟨hr.1,he⟩)
    rw [affineDensity,if_neg he.ne]
    refine ⟨hg.fromShape_density hs,?_,fun t ht => ?_⟩
    · rw [hg.fromShape_support hs,hc]
    · rw [densityRadius,hg.to_from hs,hd t ht]

theorem affine_density_attains (hs : 0 < s) (hk : Body K) (hz : z ∈ K)
    (hr : r ∈ Icc (0:ℝ) 1) :
    SDensity s (affineDensity s K z r) ∧
    ∀ q : ℝ, 0 < q → mStar (densityRadius s (affineDensity s K z r)) q = r ∧
      detAt (densityP s (affineDensity s K z r)) q = sharpR q r := by
  obtain ⟨h,_,hd⟩ := affine_density_spec hs hk hz hr
  have e := (h.sharp_fixed hs zero_lt_one le_rfl hr).mpr (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
  have hp := h.propagate85 hs zero_lt_one le_rfl (by rw [e.1,e.2])
  rw [e.1] at hp
  exact ⟨h,fun q hq => ⟨(hp q hq).1,(hp q hq).2.2⟩⟩

/-- The exact minimum in (8.5) over the original class of planar densities. -/
theorem density_minimum85 (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    IsLeast {d : ℝ | ∃ f : Plane → ℝ, SDensity s f ∧
        mStar (densityRadius s f) q = r ∧ detAt (densityP s f) q = d}
      (sharpR q r) := by
  constructor
  · obtain ⟨z,hz⟩ := unit_ball_body.nonempty
    obtain ⟨h,he⟩ := affine_density_attains hs unit_ball_body hz hr
    exact ⟨_,h,he q hq⟩
  · rintro d ⟨f,h,hm,he⟩
    rw [← he,← hm]
    exact (h.sharp_radius hs hq hu).1

/-- The normalized hinged density realizes (8.6) with nonzero denominator. -/
theorem gauge_density_attains (hs : 0 < s) (hk : Body K) (hz : z ∈ K) (hq : 0 < q)
    (hc : 0 < c) (hb : c*(1-xi q) ≤ 1) :
    let f := fromShape s (gaugeHeight K z (xi q) c)
    SDensity s f ∧ closure (positive f) = K ∧
      0 < radiusH (densityRadius s f) q ∧
      radiusW (densityRadius s f) q = sharpC q * radiusH (densityRadius s f) q ^ 2 := by
  have hi := xi_mem hq
  have hi' : xi q ∈ Ico (0:ℝ) 1 := ⟨hi.1.le,hi.2⟩
  obtain ⟨hg,hk',hd⟩ := gaugeHeight_shape hk hz hi' hc hb
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      radius (gaugeHeight K z (xi q) c) t = bent (xi q) c t :=
    hd t ⟨ht.1.le,ht.2.le⟩
  dsimp only
  refine ⟨hg.fromShape_density hs,?_,?_⟩
  · rw [hg.fromShape_support hs,hk']
  · rw [densityRadius,hg.to_from hs]
    exact ⟨bent_H_pos hq hc hb he,(hg.radius_spec.equality hq).mpr (Or.inr ⟨c,hc,hb,he⟩)⟩

/-- No larger coefficient in (8.6) works even on normalized planar densities. -/
theorem density_best_constant86 (hs : 0 < s) (hq : 0 < q) :
    IsGreatest {C : ℝ | ∀ f : Plane → ℝ, SDensity s f →
      C * radiusH (densityRadius s f) q ^ 2 ≤ radiusW (densityRadius s f) q}
      (sharpC q) := by
  constructor
  · intro f hf
    exact hf.bound86 hs hq
  · intro C hC
    obtain ⟨z,hz⟩ := unit_ball_body.nonempty
    obtain ⟨h,_,hp,he⟩ := gauge_density_attains hs unit_ball_body hz hq one_pos
      (by linarith [(xi_mem hq).1])
    exact le_of_mul_le_mul_right ((hC _ h).trans_eq he) (sq_pos_of_pos hp)

end Planar.Geometry
