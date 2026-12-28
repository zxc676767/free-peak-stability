import XTWeight

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref

variable {n : ℕ} {s C : ℝ} {f : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {F : ℝ → ℝ}

theorem majorant (hs : 0<1+(n:ℝ)*s) (C : ℝ) :
    IntegrableOn (fun y => Real.exp (-y)*(C*(1+T s y^n))) (Ioi 0) := by
  have h₀ := XT.w_int (s:=s) (n:=0) (by norm_num)
  refine ((h₀.add (XT.w_int hs)).const_mul C).congr ?_
  filter_upwards with y
  simp only [Pi.add_apply,XT.w,pow_zero,mul_one]
  ring

/-- Normalization may vanish at arbitrarily many indices. Only the
    normalized pointwise limits and a common integrable bound are used. -/
theorem integrate (hs : 0<1+(n:ℝ)*s)
    (hm : ∀ᶠ j in atTop, AEStronglyMeasurable (fun y => Real.exp (-y)*f j y)
      (volume.restrict (Ioi 0)))
    (hlim : ∀ y>0, Tendsto (fun j => f j y/d j) atTop (𝓝 (F y)))
    (hb : ∀ᶠ j in atTop, ∀ y>0, |f j y/d j| ≤ C*(1+T s y^n)) :
    Tendsto (fun j => (∫ y in Ioi 0, Real.exp (-y)*f j y)/d j) atTop
      (𝓝 (∫ y in Ioi 0, Real.exp (-y)*F y)) := by
  simp_rw [←integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => Real.exp (-y)*(C*(1+T s y^n))) ?_ ?_ (majorant hs C) ?_
  · filter_upwards [hm] with j hj
    exact (hj.aemeasurable.div_const _).aestronglyMeasurable
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs,mul_div_assoc,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hj y hy) (Real.exp_pos _).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simpa only [mul_div_assoc] using (hlim y hy).const_mul (Real.exp (-y))

theorem mass_value (n : ℕ) (s c : ℝ) :
    (∫ y in Ioi 0, Real.exp (-y)*
      (T s y^n*|(T s y)⁻¹-(T s (XT.cut n s))⁻¹| * c)) = c*XT.spread n s := by
  rw [XT.spread,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [XT.loss,XT.median,XT.w]
  ring

end Planar.ZT
