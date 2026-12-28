import FixedDerivative
import MinusMatch
import MinusGauges

/-! Fixed first moment, allowing every q > 0. Feasibility truncates the
permitted knots at y. The optimizer is obtained by clamping xi q to y. -/

noncomputable section
open MeasureTheory Set
namespace Planar
variable {a c q r y H : ℝ} {D : ℝ → ℝ}

theorem ratioC_exact (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    radiusW (bent a c) q = ratioC q a * radiusH (bent a c) q ^ 2 := by
  rw [ratioC,bent_radiusW c hq ha,bent_radiusH c hq ha,mul_pow,
    mul_comm (c^2) ((piM q (hinge a)-rho q (hinge a))^2),← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos
      (sub_pos.mpr (hinge_excess_pos hq ha))).ne',mul_comm]

theorem ratioC_xi (hq : 0 < q) : ratioC q (xi q) = sharpC q := by
  obtain ⟨_,hp,he⟩ := bent_attains hq one_pos (by linarith [(xi_mem hq).1])
  rw [ratioC_exact hq (xi_mem hq)] at he
  exact mul_right_cancel₀ (sq_pos_of_pos hp).ne' he

theorem ratioC_threshold (hq : 0 < q) (hy : y ∈ Ioo (0:ℝ) 1)
    (he : hingeCap q y = 1-r) :
    ratioC q (min y (xi q)) = sharpC q ↔ xi q / (q*(1-xi q)) ≤ r := by
  rw [← fixed_threshold hq hy he,← ratioC_xi hq]
  constructor
  · intro h
    have hd := (ratioC_strict_left hq).injOn
      (show min y (xi q) ∈ Ioc (0:ℝ) (xi q) from
        ⟨lt_min hy.1 (xi_mem hq).1,min_le_right _ _⟩)
      (right_mem_Ioc.mpr (xi_mem hq).1) h
    exact hd ▸ min_le_left _ _
  · intro h
    rw [min_eq_right h]

theorem Radius.H_nonneg (hd : Radius D) (hq : 0 < q) : 0 ≤ radiusH D q := by
  obtain ⟨μ,hμ,hs,he⟩ := hd.law
  rw [(radius_moments hs he hq).1]
  exact momH_nonneg hs hq

theorem Radius.W_endpoints (hd : Radius D) (hq : 0 < q)
    (hr : mStar D q = 0 ∨ mStar D q = 1) :
    radiusH D q = 0 ∧ radiusW D q = 0 := by
  have hH : radiusH D q = 0 := by
    by_contra hn
    have hh := lt_of_le_of_ne (hd.H_nonneg hq) (Ne.symm hn)
    have hm : Prescribed D q (mStar D q) (radiusH D q) := ⟨rfl,rfl⟩
    have hr' := (hd.ratio_mem hq hh).1
    have hr'' := (mul_pos hq hh).trans (hm.strict_H hd hq hh)
    rcases hr with h|h <;> linarith only [h,hr',hr'']
  exact ⟨hH,(Geometry.radius_zero_pair hd hq
    (show Prescribed D q (mStar D q) 0 from ⟨rfl,hH⟩)).2⟩

structure FixedCut (q r y : ℝ) : Prop where
  exponent : 0 < q
  moment : r ∈ Ioo (0:ℝ) 1
  knot : y ∈ Ioo (0:ℝ) 1
  cap : hingeCap q y = 1-r

def fixedSlope (q r a : ℝ) := (1-r)/rho q (hinge a)
def fixedRadius (q r y : ℝ) := bent (min y (xi q)) (fixedSlope q r (min y (xi q)))

theorem fixedCut_unique (hq : 0 < q) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃! y, FixedCut q r y := by
  obtain ⟨y,⟨hy,he⟩,hu⟩ := fixed_cutoff_unique hq hr
  exact ⟨y,⟨hq,hr,hy,he⟩,fun _ h => hu _ ⟨h.knot,h.cap⟩⟩

namespace FixedCut
variable (h : FixedCut q r y)
include h

theorem star_mem : min y (xi q) ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_min h.knot.1 (xi_mem h.exponent).1,(min_le_left _ _).trans_lt h.knot.2⟩

theorem candidate : MinCandidate q r (radiusH (fixedRadius q r y) q)
    (min y (xi q)) (fixedSlope q r (min y (xi q))) := by
  have hd := rho_hinge_all_pos h.exponent h.star_mem
  refine ⟨h.star_mem,div_pos (sub_pos.mpr h.moment.2) hd,
    (fixed_cap_iff h.exponent h.knot h.cap h.star_mem).mpr (min_le_left _ _),?_,rfl⟩
  rw [bent_mStar _ h.exponent h.star_mem,fixedSlope,div_mul_cancel₀ _ hd.ne',sub_sub_cancel]

theorem H_pos : 0 < radiusH (fixedRadius q r y) q := by
  rw [fixedRadius,bent_radiusH _ h.exponent h.star_mem]
  exact mul_pos h.candidate.slope (sub_pos.mpr (hinge_excess_pos h.exponent h.star_mem))

theorem permitted (hc : MinCandidate q r H a c) : a ∈ Ioc (0:ℝ) y := by
  refine ⟨hc.knot.1,(fixed_cap_iff h.exponent h.knot h.cap hc.knot).mp ?_⟩
  rw [← (hc.params h.exponent).1]
  exact hc.cap

end FixedCut
end Planar
