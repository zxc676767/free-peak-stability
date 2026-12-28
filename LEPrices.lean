import LEPivot
import HPPlaneOptimal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s t c d u r : ℝ}

attribute [local instance] unit_prob
variable {F L : ℝ → ℝ}

/-- The gap at the upper face fixes H.  The remaining two capacities
    bound the aspect parameter linearly and quadratically. -/
theorem prices_formula (hs : 0<1+2*s) (h : QData s F L)
    (hc : c ∈ Ioo (-1:ℝ) 1) :
    let H := F (-c)
    let u := FG.objective F L c / H
    0<u ∧ 0<H ∧ u*H=FG.objective F L c ∧ Prices s c u H := by
  letI := ν_prob hs
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := h
  have hc' : -c ∈ Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have hF := HP.quantile_pos ha hc
  have hH := HP.quantile_pos ha hc'
  have hL := HP.quantile_pos hb hc'
  let x := FG.objective F L c
  have hx : 0 < x := lt_min hF (Real.sqrt_pos.mpr (mul_pos hH hL))
  have h₁ : x ≤ F c := min_le_left _ _
  have h₂ : x^2 ≤ F (-c)*L (-c) := by
    have hle : x ≤ Real.sqrt (F (-c)*L (-c)) := min_le_right _ _
    exact (sq_le_sq₀ hx.le (Real.sqrt_nonneg _)).mpr hle |>.trans_eq
      (Real.sq_sqrt (mul_pos hH hL).le)
  let u := x / F (-c)
  have hu : 0<u := div_pos hx hH
  have he : u*F (-c) = x := div_mul_cancel₀ x hH.ne'
  have hq : u^2*F (-c) ≤ L (-c) := by
    apply le_of_mul_le_mul_left _ hH
    rw [← he,mul_pow] at h₂
    linarith only [h₂]
  refine ⟨hu,hH,he,?_⟩
  change Prices s c u (F (-c))
  refine ⟨ordinary_price hs ha (Ioo_subset_Icc_self hc) le_rfl
    (by linarith only [hF,hH]),ordinary_price hs ha (Ioo_subset_Icc_self hc)
    (by linarith only [hH,he,hx]) (he.trans_le h₁),wall_price hs ha hb hc
      (neg_le_neg hq) ?_⟩
  exact (neg_nonpos.mpr (mul_nonneg (sq_nonneg u) hH.le)).trans hF.le

theorem prices (hs : 0<1+2*s) (h : QData s F L)
    (hc : c ∈ Ioo (-1:ℝ) 1) :
    ∃ u H, 0<u ∧ 0<H ∧ u*H=FG.objective F L c ∧ Prices s c u H :=
  ⟨_,_,prices_formula hs h hc⟩

theorem prices_optimal (hs : 0<1+2*s) :
    ∃ F L c u H, QData s F L ∧ c ∈ Ioo (-1:ℝ) 1 ∧
      IsMaxOn (FG.objective F L) (Icc (-1:ℝ) 1) c ∧
      0<u ∧ 0<H ∧ u*H=FG.objective F L c ∧ Prices s c u H := by
  obtain ⟨F,L,h,c,⟨hc,_,hm⟩,_⟩ := QData_exists hs
  obtain ⟨u,H,hp⟩ := prices hs h hc
  exact ⟨F,L,c,u,H,h,hc,hm,hp⟩

end Planar.LB

