import FixedPoint

/-! Sharp fixed-moment coefficient on concave radii. Equality is specified
pointwise, both for the affine branch and the positive-gap branch. -/

noncomputable section
open MeasureTheory Set
namespace Planar
variable {q r y : ℝ} {D : ℝ → ℝ}

theorem affine_zero_H (hr : r ∈ Icc (0:ℝ) 1) (hq : 0 < q)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-r)*t) :
    radiusH D q = 0 := by
  have hm (v : ℝ) (hv : 0 < v) : mStar D v = r := by
    letI := endpoint_prob hr
    rw [mStar_eq (endpoint_support r) (fun t ht => by
      rw [he t ht,endpoint_cdf hr t ht,mul_comm t]) hv,(endpoint_eq hr hv).1]
  rw [radiusH,hm _ hq,hm (q+1) (by linarith),sub_self]

namespace FixedCut
variable (h : FixedCut q r y)
include h

theorem fixed_bound (hd : Radius D) (hm : mStar D q = r) :
    ratioC q (min y (xi q)) * radiusH D q ^ 2 ≤ radiusW D q ∧
    (radiusW D q = ratioC q (min y (xi q)) * radiusH D q ^ 2 ↔
      (∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-r)*t) ∨
      (∀ t ∈ Ioo (0:ℝ) 1, D t = fixedRadius q r y t)) := by
  have hq := h.exponent
  rcases (hd.H_nonneg hq).eq_or_lt with h0|hp
  · obtain ⟨ha,hw⟩ := Geometry.radius_zero_pair hd hq
      (show Prescribed D q r 0 from ⟨hm,h0.symm⟩)
    rw [hw,← h0]
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact ⟨le_rfl,iff_of_true rfl (Or.inl ha)⟩
  have hh : Prescribed D q r (radiusH D q) := ⟨hm,rfl⟩
  obtain ⟨a,c,hc⟩ := minCandidate_exists_pos hd hh hq hp
  obtain ⟨hl,he⟩ := hc.optimal hq hd hh
  have hw := ratioC_exact hq hc.knot c
  rw [hc.dataPair.2] at hw
  have hmul := mul_le_mul_of_nonneg_right (ratioC_le hq h.knot (h.permitted hc))
    (sq_nonneg (radiusH D q))
  refine ⟨hmul.trans (hw.ge.trans hl),?_⟩
  constructor
  · intro hw'
    have hle : ratioC q (min y (xi q)) * radiusH D q ^ 2 ≤ radiusW (bent a c) q :=
      hmul.trans hw.ge
    have hw'' := hl.antisymm (hw'.le.trans hle)
    have ha : a = min y (xi q) := by
      by_contra hn
      have hlt := mul_lt_mul_of_pos_right (ratioC_unique hq h.knot (h.permitted hc) hn)
        (sq_pos_of_pos hp)
      exact hlt.ne (hw'.symm.trans (hw''.symm.trans hw))
    right
    rw [fixedRadius,← ha,fixedSlope,← (hc.params hq).1]
    exact he.mp hw''.symm
  · rintro (ha|hb)
    · exact (hp.ne' (affine_zero_H ⟨h.moment.1.le,h.moment.2.le⟩ hq ha)).elim
    · have heq := h.candidate.dataPair.transfer hb
      rw [heq.2]
      exact ((h.candidate.optimal hq hd heq).2.mpr hb).trans
        (ratioC_exact hq h.star_mem _)

theorem best_radius :
    IsGreatest {C : ℝ | ∀ D, Radius D → mStar D q = r →
      C * radiusH D q ^ 2 ≤ radiusW D q} (ratioC q (min y (xi q))) := by
  refine ⟨fun _ hd hm => (h.fixed_bound hd hm).1,?_⟩
  intro C hC
  have hc := h.candidate
  have hd := bent_radius hc.knot hc.slope hc.cap
  exact le_of_mul_le_mul_right ((hC _ hd hc.dataPair.1).trans_eq
    (ratioC_exact h.exponent hc.knot _)) (sq_pos_of_pos h.H_pos)

end FixedCut
end Planar
