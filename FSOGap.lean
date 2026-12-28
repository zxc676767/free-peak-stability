import FOGap

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}
theorem band_gap (h : Law s f) (hM : M g = M f)
    (hf : level f t = band z (M f) a b) (hg : level g t = band z (M f) u v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    TD.gap f g t = Real.exp (-t)*|a-u| + Real.exp (-t)*|b-v| := by
  have hp := h.M_eq.1
  have he := TD.strip_eq f t
  have he' := TD.strip_eq g t
  rw [hf] at he
  rw [hM,hg] at he'
  unfold TD.gap
  simp_rw [congrFun he,congrFun he']
  rw [indicator_diff (E := band z (M f) a b) (F := band z (M f) u v) (box_compact _ _) (box_compact _ _)
    (mul_nonneg hp.le (Real.exp_pos _).le)]
  have hi := band_vol z hp ha hb
  have hj := band_vol z hp hu hv
  have hk := band_vol z hp (le_min ha hu) (le_min hb hv)
  rw [← band_inter z hp] at hk
  have hh (x y : ℝ) : |x-y| = x+y-2*min x y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  rw [hh,hh]
  linear_combination Real.exp (-t)*hi + Real.exp (-t)*hj - 2*Real.exp (-t)*hk

end Planar.FSO
