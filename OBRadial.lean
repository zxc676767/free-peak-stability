import LDQuantile
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s x t : ℝ}

attribute [local instance] unit_prob

theorem W_median (hs : 0<1+2*s) :
    (∫ z in {z | W s z < 1}, W s z ∂unit.prod (ν s)) ≤ 1/2 := by
  letI := ν_prob hs
  have hm := measurableSet_lt (W_meas s) (measurable_const (a:=(1:ℝ)))
  have hi := (W_int hs).indicator hm
  rw [← integral_indicator hm,integral_prod_symm _ hi]
  nth_rw 1 [← integral_const (μ:=ν s) (1/2:ℝ) |>.trans
    (show (ν s).real univ • (1/2:ℝ)=1/2 by simp)]
  apply integral_mono_ae hi.integral_prod_right (integrable_const _)
  filter_upwards [Z_pos hs,hi.prod_left_ae] with t ht hi'
  let c := min 1 (1/(2*Z s t))
  have hc : 0≤c := by unfold c; positivity
  have hd : c≤1 := min_le_left _ _
  have hl : c*(2*Z s t) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  calc
    _ ≤ ∫ r, (Ioc (0:ℝ) c).indicator (fun x => 2*x*Z s t) r ∂unit := by
      apply integral_mono_ae hi' ((twice_int.mul_const (Z s t)).indicator measurableSet_Ioc)
      filter_upwards [unit_ae] with r hr
      by_cases h : W s (r,t)<1
      · have h' : r≤1/(2*Z s t) := (le_div_iff₀ (by positivity)).mpr (by
          change 2*r*Z s t < 1 at h; linarith)
        rw [indicator_of_mem (show (r,t) ∈ {z | W s z < 1} from h),
          indicator_of_mem (show r ∈ Ioc (0:ℝ) c from ⟨hr.1,le_min hr.2 h'⟩)]
        exact le_rfl
      rw [indicator_of_not_mem (show (r,t) ∉ {z | W s z < 1} from h)]
      have := hr.1
      simp only [indicator]
      split <;> positivity
    _ = c^2*Z s t := by
      rw [integral_indicator measurableSet_Ioc]
      unfold unit JW.unit
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hd),
        integral_mul_const,integral_const_mul,← intervalIntegral.integral_of_le hc,integral_id]
      ring
    _ ≤ _ := by linarith only [hd,mul_le_mul_of_nonneg_left hl hc]

end Planar.LB
