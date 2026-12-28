import FOCoord
import TPFubini

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FO
open Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {m a b c u v t y : ℝ}

theorem indicator_diff {E F : Set (Space 1)} (hE : IsCompact E)
    (hF : IsCompact F) (hm : 0 ≤ m) :
    (∫ x, |E.indicator (fun _ => m) x - F.indicator (fun _ => m) x|) =
    (volume.real E+volume.real F-2*volume.real (E ∩ F))*m := by
  let φ : Space 1 → ℝ := fun _ => m
  have e : (fun x => |E.indicator φ x - F.indicator φ x|) =
      fun x => (E.indicator φ x+F.indicator φ x) - 2*(E ∩ F).indicator φ x := by
    funext x
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ F <;>
      simp [indicator,hx,hy,φ,abs_of_nonneg hm]
    ring
  have hi {S : Set (Space 1)} (h : IsCompact S) : Integrable (S.indicator φ) :=
    (integrable_indicator_iff h.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr h.measure_lt_top))
  have hc := hE.inter hF
  have hsum : Integrable (fun x => E.indicator φ x + F.indicator φ x) volume :=
    (hi hE).add (hi hF)
  have hmul : Integrable (fun x => 2 * (E ∩ F).indicator φ x) volume :=
    (hi hc).const_mul 2
  rw [e,integral_sub hsum hmul,
    integral_add (hi hE) (hi hF),integral_const_mul]
  unfold φ
  rw [integral_indicator_const _ hE.measurableSet,integral_indicator_const _ hF.measurableSet,
    integral_indicator_const _ hc.measurableSet]
  simp only [smul_eq_mul]
  ring

theorem band_gap (h : Law 0 f) (hM : M g = M f)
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

end Planar.FO
