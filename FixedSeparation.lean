import FixedFrontier

/-! At positive gaps the two endpoint problems coincide precisely on
the upper boundary of the feasible moment region. Everywhere in its
interior, minimizing W strictly increases the determinant compared to
the W maximizer. -/

noncomputable section
open MeasureTheory Set
namespace Planar
open Compare Delta
variable {q r H a b c y p : ℝ} {D : ℝ → ℝ}

theorem Candidate.saturation (h : FixedCut q r y) (hp : Candidate q r H p b)
    (he : p = 0) : H = fixedGap q r y := by
  subst p
  have hD : Dplus 0 b = bent b (1/(1-b)) := by
    ext t
    simp only [Dplus,bent,zero_mul,sub_zero]
  have hm := hp.dataPair.1
  rw [hD,bent_mStar _ h.exponent hp.knot,one_div,inv_mul_eq_div] at hm
  have hcap : hingeCap q b = 1-r := by
    unfold hingeCap
    linarith only [hm]
  have hb := (hingeCap_strict h.exponent).injOn ⟨hp.knot.1.le,hp.knot.2⟩
    ⟨h.knot.1.le,h.knot.2⟩ (hcap.trans h.cap.symm)
  subst b
  have hm' := hp.dataPair.2
  have hc := (h.gap_candidate (right_mem_Ioc.mpr h.knot.1)).dataPair.2
  rw [h.maxGap_profile] at hc
  exact hm'.symm.trans hc

theorem common_profile_boundary (h : FixedCut q r y) (hp : Candidate q r H p b)
    (hm : MinCandidate q r H a c)
    (he : ∀ t ∈ J, bent a c t = Dplus p b t) : H = fixedGap q r y := by
  have ht : min a b ∈ J := ⟨lt_min hm.knot.1 hp.knot.1,
    (min_le_left _ _).trans_lt hm.knot.2⟩
  have e := he (min a b) ht
  rw [bent,max_eq_right (sub_nonpos.mpr (min_le_left _ _)),mul_zero,sub_zero,
    Dplus_left p (min_le_right _ _)] at e
  apply hp.saturation h
  exact (mul_eq_zero.mp (show p*min a b = 0 by linarith only [e])).resolve_right ht.1.ne'

theorem endpoint_distinct (h : FixedCut q r y) (hu : q ≤ 1)
    (hp : Candidate q r H p b) (hm : MinCandidate q r H a c)
    (hi : H < fixedGap q r y) :
    radiusW (bent a c) q < radiusW (Dplus p b) q := by
  obtain ⟨ν,hν,hprof⟩ := (bent_radius hm.knot hm.slope hm.cap).realize
  obtain ⟨_,_,hl,he⟩ := hp.optimal h.exponent hu hprof hm.dataPair
  exact lt_of_le_of_ne hl fun e => hi.ne (common_profile_boundary h hp hm (he.mp e))

namespace Geometry
variable {s : ℝ} {f g : Plane → ℝ}

/-- The numerical example after 8.8 extends to every interior pair. -/
theorem interior_order (hs : 0 < s) (h : FixedCut q r y) (hu : q ≤ 1)
    (hi : H ∈ Ioo (0:ℝ) (fixedGap q r y))
    (hf : Admissible s q r H f) (hg : Admissible s q r H g)
    (hl : IsLeast (attainableW s q r H) (radiusW (densityRadius s f) q))
    (hu' : IsGreatest (attainableW s q r H) (radiusW (densityRadius s g) q)) :
    radiusW (densityRadius s f) q < radiusW (densityRadius s g) q ∧
    detAt (densityP s g) q < detAt (densityP s f) q := by
  have hq := h.exponent
  obtain ⟨a,hm⟩ := h.gap_inverse ⟨hi.1,hi.2.le⟩
  obtain ⟨p,b,hp⟩ := candidate_exists (hf.1.toShape_spec hs).radius_spec hf.2 hq hu hi.1
  have em := hl.unique (minus_minimum hm hs hq)
  have ep : radiusW (densityRadius s g) q = radiusW (Dplus p b) q := by
    obtain ⟨g',hg',he'⟩ := density_attains hs hp
    exact (density_optimal hs hq hu hp hg).2.2.1.antisymm
      (hu'.2 ⟨g',hg',(density_optimal hs hq hu hp hg').2.2.2.mpr he'⟩)
  have hlt := endpoint_distinct h hu hp hm hi.2
  obtain ⟨hdet,he,_,heW⟩ := density_optimal hs hq hu hp hf
  obtain ⟨_,heg,_,hegW⟩ := density_optimal hs hq hu hp hg
  rw [em,ep,heg.mpr (hegW.mp ep)]
  exact ⟨hlt,lt_of_le_of_ne hdet fun hn => hlt.ne (em.symm.trans (heW.mpr (he.mp hn.symm)))⟩

theorem endpoint_coincidence (hs : 0 < s) (h : FixedCut q r y) (hu : q ≤ 1)
    (hf : Admissible s q r H f) (hg : Admissible s q r H g)
    (hl : IsLeast (attainableW s q r H) (radiusW (densityRadius s f) q))
    (hu' : IsGreatest (attainableW s q r H) (radiusW (densityRadius s g) q)) :
    (radiusW (densityRadius s f) q = radiusW (densityRadius s g) q ↔
      H = 0 ∨ H = fixedGap q r y) := by
  constructor
  · intro he
    obtain ⟨h0,h1⟩ := h.gap_mem (hf.1.toShape_spec hs).radius_spec hf.2
    rcases h0.eq_or_lt with h0|h0
    · exact Or.inl h0.symm
    rcases h1.eq_or_lt with h1|h1
    · exact Or.inr h1
    exact ((interior_order hs h hu ⟨h0,h1⟩ hf hg hl hu').1.ne he).elim
  · rintro (rfl|rfl)
    · exact (radius_zero_pair (hf.1.toShape_spec hs).radius_spec h.exponent hf.2).2.trans
        (radius_zero_pair (hg.1.toShape_spec hs).radius_spec h.exponent hg.2).2.symm
    · have hm := h.gap_candidate (right_mem_Ioc.mpr h.knot.1)
      exact ((minus_family_iff hm hs h.exponent).mpr ((max_gap_family hs h).mp hf)).2.trans
        ((minus_family_iff hm hs h.exponent).mpr ((max_gap_family hs h).mp hg)).2.symm

end Geometry
end Planar
