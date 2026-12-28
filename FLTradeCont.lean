import FLZero

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

theorem mass_cont (hs : 0 < 1+(n:ℝ)*s) :
    ContinuousOn (fun c => moment n (high s c) 0) (Icc 0 1) := by
  unfold moment
  apply continuousOn_of_dominated (bound:=fun y => Real.exp (-y)*(high s 1 y)^n*y^0)
  · intro c hc
    exact (moment_int (high_arc s hc.1) hs (by decide : 0 ≤ 2)).aestronglyMeasurable
  · intro c hc
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    have h₁ := (high_arc s hc.1).pos y hy
    have h₂ : high s c y ≤ high s 1 y := add_le_add_left hc.2 _
    simp only [pow_zero,mul_one,Real.norm_of_nonneg (mul_nonneg
      (Real.exp_pos _).le (pow_nonneg h₁.le n))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le h₂ n) (Real.exp_pos _).le
  · exact moment_int (high_arc s zero_le_one) hs (by decide : 0 ≤ 2)
  · filter_upwards with y
    unfold BP.high
    fun_prop

theorem flat_price (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) :
    V.dist n s c = ∫ y in Ioi (0:ℝ), max (ref n s y - V.flat n s c y) 0 := by
  have hi := (Flat.density_stats hs hc).1
  have hj := (Flat.ref_stats hs).1
  have he (x y : ℝ) : max (y-x) 0 = (|x-y|+(y-x))/2 := by
    rcases le_total x y with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)];ring
  have hp : IntegrableOn (fun y => |V.flat n s c y - ref n s y|) (Ioi 0) := (hi.sub hj).abs
  have hh : IntegrableOn (fun y => ref n s y - V.flat n s c y) (Ioi 0) := hj.sub hi
  simp_rw [he]
  rw [integral_div,integral_add hp.integrable hh.integrable,
    integral_sub hj.integrable hi.integrable,(Flat.ref_stats hs).2.1,
    (Flat.density_stats hs hc).2.2.2.1,sub_self,add_zero]
  rfl

theorem fixed_cont (hs : 0 < 1+(n:ℝ)*s) : ContinuousOn (V.dist n s) (Icc 0 1) := by
  have hc : ContinuousOn
      (fun c => ∫ y in Ioi (0:ℝ), max (ref n s y - V.flat n s c y) 0) (Icc 0 1) := by
    apply continuousOn_of_dominated (bound:=ref n s)
    · intro c h
      have hh : Continuous (V.flat n s c) :=
        ((Real.continuous_exp.comp continuous_neg).mul
          (((T_continuous s).add continuous_const).pow _)).div_const _
      exact (((Flat.p_cont _ _).sub hh).max continuous_const).aestronglyMeasurable
    · intro c h
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      have hp : 0 ≤ V.flat n s c y := div_nonneg
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg ((high_arc s h.1).pos _ hy).le n))
        (mass_pos (high_arc s h.1) hs).le
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ hp) (ref_pos hs hy).le
    · exact (Flat.ref_stats hs).1
    · filter_upwards with y
      have ht : ContinuousOn (fun c => V.flat n s c y) (Icc 0 1) :=
        (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow n)).div
          (mass_cont hs) (fun _ h => (mass_pos (high_arc s h.1) hs).ne')
      exact continuous_max.comp_continuousOn ((continuousOn_const.sub ht).prodMk continuousOn_const)
  exact hc.congr fun _ h => flat_price hs h.1

end Planar.FL

