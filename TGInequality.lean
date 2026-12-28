import TGGaussian

/-! A sharp bound for the product of the two Gaussian tails.
The derivative of the nonnegative remainder is the Gaussian density
times a concave function on the positive half-line. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.TG


theorem H_diff {x y : ℝ} (h : x ≤ y) : H y - H x = ∫ t in x..y, G t := by
  rw [intervalIntegral.integral_of_le h,H,H,← Iic_union_Ioc_eq_Iic h,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc G_int.integrableOn
      G_int.integrableOn,add_sub_cancel_left]

theorem H_deriv (x : ℝ) : HasDerivAt H (G x) x := by
  have he : H = fun u => H 0 + ∫ t in (0:ℝ)..u, G t := by
    ext u
    rcases le_total 0 u with hu|hu
    · rw [← H_diff hu]; ring
    rw [intervalIntegral.integral_symm,← H_diff hu]
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (G_continuous.intervalIntegrable 0 x)
    G_continuous.stronglyMeasurable.stronglyMeasurableAtFilter G_continuous.continuousAt).const_add _

theorem H_continuous : Continuous H :=
  continuous_iff_continuousAt.mpr fun x => (H_deriv x).continuousAt

private def slope (x : ℝ) := 4 * (2 * H x - K) - K^2 * x
private def rem (x : ℝ) := (2 * H x - K)^2 + K^2 * G x - K^2

private theorem slope_zero : slope 0 = 0 := by rw [slope,H_zero]; ring
private theorem rem_zero : rem 0 = 0 := by rw [rem,H_zero,G_zero]; ring

private theorem slope_deriv (x : ℝ) : HasDerivAt slope (8 * G x - K^2) x := by
  convert ((((H_deriv x).const_mul 2).sub_const K).const_mul 4).sub
    ((hasDerivAt_id' x).const_mul (K^2)) using 1
  ring

private theorem rem_deriv (x : ℝ) : HasDerivAt rem (G x * slope x) x := by
  convert (((((H_deriv x).const_mul 2).sub_const K).pow 2).add
    ((G_deriv x).const_mul (K^2))).sub_const (K^2) using 1
  simp only [slope]
  norm_num
  ring

private theorem rem_limit : Tendsto rem atTop (𝓝 0) := by
  have hh := ((((H_limit.const_mul 2).sub_const K).pow 2).add
    (G_limit.const_mul (K^2))).sub_const (K^2)
  rw [show (2 * K - K)^2 + K^2 * 0 - K^2 = 0 by ring] at hh
  exact hh

private theorem slope_concave : ConcaveOn ℝ (Ici 0) slope := by
  have hd : Differentiable ℝ slope := fun x => (slope_deriv x).differentiableAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn ?_
  intro x hx y hy hxy
  rw [(slope_deriv x).deriv,(slope_deriv y).deriv]
  have hg := G_antitone (interior_subset hx) (interior_subset hy) hxy
  linarith only [hg]

private theorem slope_nonneg {x : ℝ} (hx : 0 < x) (ha : 0 ≤ slope x)
    {y : ℝ} (hy : y ∈ Icc 0 x) : 0 ≤ slope y := by
  have hb := div_nonneg hy.1 hx.le
  have hc := sub_nonneg.mpr ((div_le_one hx).mpr hy.2)
  have hh := slope_concave.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hc hb (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
    div_mul_cancel₀ _ hx.ne',slope_zero,mul_zero,zero_add] at hh
  exact (mul_nonneg hb ha).trans hh

private theorem rem_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rem x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,rem_zero]
  have hd : Differentiable ℝ rem := fun y => (rem_deriv y).differentiableAt
  by_cases ha : 0 ≤ slope x
  · have hm : MonotoneOn rem (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro y hy
      rw [(rem_deriv y).deriv]
      exact mul_nonneg (G_pos y).le (slope_nonneg h ha (interior_subset hy))
    rw [← rem_zero]
    exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hm : AntitoneOn rem (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x) hd.continuous.continuousOn
      hd.differentiableOn ?_
    intro y hy
    have hy' : x ≤ y := interior_subset hy
    rw [(rem_deriv y).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (G_pos y).le (le_of_not_gt ?_)
    intro hh
    exact ha (slope_nonneg (h.trans_le hy') hh.le ⟨hx,hy'⟩)
  apply le_of_tendsto rem_limit
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy

theorem inequality (x : ℝ) : H x * (K - H x) ≤ K^2 / 4 * G x := by
  rcases le_total 0 x with hx|hx
  · have hh := rem_nonneg hx
    unfold rem at hh
    linarith only [hh]
  have hh := rem_nonneg (neg_nonneg.mpr hx)
  rw [rem,G_neg,H_neg] at hh
  linarith only [hh]

end Planar.TG
