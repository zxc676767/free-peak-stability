import BEIAlign
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

theorem dual_bound (hk : PR.Solid K) (hr : 0<R) (hh : closedBall 0 R⊆K)
    (l : Dual (m+2)) (he : supVal K l=1) : ‖l‖≤1/R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  by_cases hx : x=0
  · simp [hx]
  have hu := norm_pos_iff.mpr hx
  have hr' := div_pos hr hu
  have hh' : ‖(R/‖x‖) • x‖≤R := by
    rw [norm_smul,Real.norm_of_nonneg hr'.le,div_mul_cancel₀ _ hu.ne']
  have hp := sup_mem hk (hh (show (R/‖x‖) • x ∈ closedBall 0 R
    by rw [mem_closedBall,dist_zero_right]; exact hh')) l
  have hn := sup_mem hk (hh (show -((R/‖x‖) • x) ∈ closedBall 0 R
    by rw [mem_closedBall,dist_zero_right,norm_neg];exact hh')) l
  rw [he,map_smul,smul_eq_mul] at hp
  rw [he,map_neg,map_smul,smul_eq_mul] at hn
  rw [Real.norm_eq_abs]
  have hq : (R/‖x‖)*|l x| ≤ 1 := by
    rw [←abs_of_pos hr',←abs_mul]
    exact abs_le.mpr ⟨by linarith only [hn],hp⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hu,one_mul] at hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,one_mul,mul_comm]
  exact hq

theorem uniform (hk : PR.Solid K) (hi : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (hU : Near K U) (hV : Near K V) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
      ∀ l : Dual (m+2), supVal (U j) l=1 → |supVal (V j) l-1|≤e j := by
  obtain ⟨t,ht,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  have hr := half_pos ht
  have hh := (closedBall_subset_ball (half_lt_self ht)).trans hb
  let M := 1/(t/2)
  unfold Near at hU hV
  have he := (hV.add hU).const_mul M
  rw [zero_add,mul_zero] at he
  refine ⟨_,he,?_⟩
  filter_upwards [MD.inside hk.compact hk.nonempty hu hU (isCompact_closedBall _ _) hh]
    with j hj
  intro l hl
  have hw := dual_bound (hu j) hr (hj.trans interior_subset) l hl
  rw [←hl,mul_add]
  apply (abs_sub_le _ (supVal K l) _).trans
  rw [abs_sub_comm (supVal (V j) l)]
  exact add_le_add ((support_near hk (hv j) l).trans
    (mul_le_mul_of_nonneg_right hw hausdorffDist_nonneg)) ((support_near hk (hu j) l).trans
    (mul_le_mul_of_nonneg_right hw hausdorffDist_nonneg))

end Planar.BEI
