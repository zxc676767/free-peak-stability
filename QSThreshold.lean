import QSOptimize

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


theorem sqrt_top : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop (t^2)] with x hx
  exact (le_abs_self t).trans ((Real.sqrt_sq_eq_abs t) ▸ Real.sqrt_le_sqrt hx)

end Planar.QS

namespace Planar.QC
open ND Dimension

theorem threshold : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ,
    Law 0 f → 0 < BL.variance f → kol f ≤
    C * (1/Real.sqrt (n:ℝ) + (1-BL.variance f/n)^((1:ℝ)/3)) := by
  have hc := QG.constant_pos
  have hk := TG.K_pos
  exact ⟨QG.constant + 1/TG.K + 1 + (2+2/TG.K),by positivity,
    fun _ hn _ hf hv => kol_le hf (QS.optimized hn hf hv)⟩

theorem normal_limit {N : ℕ → ℕ} {f : ∀ j, Space (N j) → ℝ}
    (hn : Tendsto N atTop atTop) (hf : ∀ᶠ j in atTop, Law 0 (f j))
    (hv : Tendsto (fun j => BL.variance (f j)/N j) atTop (𝓝 1)) :
    Tendsto (fun j => kol (f j)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := threshold
  have hp := (QS.sqrt_top.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn)).const_div_atTop 1
  have hd := (Real.continuousAt_rpow_const (1-1) (1/3)
    (Or.inr (by norm_num))).tendsto.comp (hv.const_sub 1)
  have hh := (hp.add hd).const_mul C
  simp only [Function.comp_apply,sub_self,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0),
    add_zero,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hf] with j hj
    exact (abs_nonneg _).trans (kol_ge hj 0)
  filter_upwards [hf,hn.eventually (eventually_gt_atTop 0),
    hv.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with j hj hN hv'
  exact hC _ hN _ hj (by
    have h := (lt_div_iff₀ (by positivity : 0 < (N j:ℝ))).mp hv'
    simpa using h)

end Planar.QC


