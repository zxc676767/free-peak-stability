import FixedOptimal

/-! Corollary 8.8, including its sharpness and complete equality cases
on genuine planar densities. All statements allow every q > 0. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry

variable {s q r y : ℝ} {f : Plane → ℝ}

theorem SDensity.fixed_ends (hf : SDensity s f) (hs : 0 < s) (hq : 0 < q)
    (he : mStar (densityRadius s f) q = 0 ∨ mStar (densityRadius s f) q = 1) :
    radiusH (densityRadius s f) q = 0 ∧ radiusW (densityRadius s f) q = 0 :=
  (hf.toShape_spec hs).radius_spec.W_endpoints hq he

theorem SDensity.fixed_iff (hf : SDensity s f) (hs : 0 < s)
    (h : FixedCut q r y) (hm : mStar (densityRadius s f) q = r) :
    radiusW (densityRadius s f) q =
      ratioC q (min y (xi q)) * radiusH (densityRadius s f) q ^ 2 ↔
      AffineDensity s f r ∨
      (∃! z, z ∈ closure (positive f) ∧ f = fromShape s
        (gaugeHeight (closure (positive f)) z (min y (xi q))
          (fixedSlope q r (min y (xi q))))) := by
  have h₀ := hf.affine_iff hs ⟨h.moment.1.le,h.moment.2.le⟩
  have h₁ := hf.gauge_iff hs ⟨h.star_mem.1.le,h.star_mem.2⟩
    h.candidate.slope h.candidate.cap
  exact (h.fixed_bound (hf.toShape_spec hs).radius_spec hm).2.trans (or_congr h₀ h₁)

theorem fixed_density_attains (hs : 0 < s) (h : FixedCut q r y)
    {K : Set Plane} {z : Plane} (hk : Body K) (hz : z ∈ K) :
    let f := fromShape s (gaugeHeight K z (min y (xi q)) (fixedSlope q r (min y (xi q))))
    SDensity s f ∧ closure (positive f) = K ∧ mStar (densityRadius s f) q = r ∧
      0 < radiusH (densityRadius s f) q ∧
      radiusW (densityRadius s f) q =
        ratioC q (min y (xi q)) * radiusH (densityRadius s f) q ^ 2 := by
  obtain ⟨hf,he,hd⟩ := minus_realize h.candidate hs hk hz
  refine ⟨hf.1,he,hf.2.1,hf.2.2.symm ▸ h.H_pos,?_⟩
  exact ((minus_equality h.candidate hs h.exponent hf).1.mpr hd).trans
    ((ratioC_exact h.exponent h.star_mem _).trans
      (congrArg (fun x : ℝ => ratioC q (min y (xi q)) * x ^ 2) hf.2.2.symm))

theorem fixed_best_density (hs : 0 < s) (h : FixedCut q r y) :
    IsGreatest {C : ℝ | ∀ f, SDensity s f → mStar (densityRadius s f) q = r →
      C * radiusH (densityRadius s f) q ^ 2 ≤ radiusW (densityRadius s f) q}
      (ratioC q (min y (xi q))) := by
  refine ⟨fun _ hf hm => (h.fixed_bound (hf.toShape_spec hs).radius_spec hm).1,?_⟩
  intro C hC
  obtain ⟨z,hz⟩ := unit_ball_body.nonempty
  obtain ⟨hf,_,hm,hp,hw⟩ := fixed_density_attains hs h unit_ball_body hz
  exact le_of_mul_le_mul_right ((hC _ hf hm).trans_eq hw) (sq_pos_of_pos hp)

/-- The direct fixed-r statement. The same constant is optimal for the
abstract radius class and the original density class. The law condition
on positive-gap extremizers uses the strict distribution function. -/
theorem corollary88 (hs : 0 < s) (hq : 0 < q) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ y ∈ Ioo (0:ℝ) 1,
      (∀ x ∈ Ioo (0:ℝ) 1, rho q (hinge x)/(1-x) = 1-r ↔ x = y) ∧
      let a := min y (xi q)
      let c := (1-r)/rho q (hinge a)
      let C := (piM q (fun t => (hinge a t)^2) - rho q (hinge a)^2) /
        (piM q (hinge a) - rho q (hinge a))^2
      0 < c ∧ c*(1-a) ≤ 1 ∧
      (C = sharpC q ↔ xi q / (q * (1-xi q)) ≤ r) ∧
      IsGreatest {B : ℝ | ∀ D, Radius D → mStar D q = r →
        B * radiusH D q ^ 2 ≤ radiusW D q} C ∧
      IsGreatest {B : ℝ | ∀ f, SDensity s f → mStar (densityRadius s f) q = r →
        B * radiusH (densityRadius s f) q ^ 2 ≤ radiusW (densityRadius s f) q} C ∧
      (∀ D, Radius D → mStar D q = r →
        (radiusW D q = C * radiusH D q ^ 2 ↔
          (∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-r)*t) ∨
          (∀ t ∈ Ioo (0:ℝ) 1, (1-D t)/t = c*hinge a t))) ∧
      (∀ f, SDensity s f → mStar (densityRadius s f) q = r →
        (radiusW (densityRadius s f) q = C * radiusH (densityRadius s f) q ^ 2 ↔
          AffineDensity s f r ∨
          (∃! z, z ∈ closure (positive f) ∧ f = fromShape s
            (gaugeHeight (closure (positive f)) z a c)))) := by
  obtain ⟨y,h,hu⟩ := fixedCut_unique hq hr
  refine ⟨y,h.knot,?_,h.candidate.slope,h.candidate.cap,ratioC_threshold hq h.knot h.cap,
    h.best_radius,fixed_best_density hs h,?_,fun _ hf hm => hf.fixed_iff hs h hm⟩
  · intro x hx
    exact ⟨fun he => hu x ⟨hq,hr,hx,he⟩,fun e => e.symm ▸ h.cap⟩
  · intro D hd hm
    refine (h.fixed_bound hd hm).2.trans (or_congr Iff.rfl ?_)
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [fixedRadius,bent_eq _ _ ht.1,div_eq_iff ht.1.ne',fixedSlope]
    constructor <;> intro he <;> linarith only [he]

end Planar.Geometry
