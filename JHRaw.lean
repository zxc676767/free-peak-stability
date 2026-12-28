import JHLaw
import HRMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem S_cond (hn : 0 < n) :
    (cond n).map (S n) = HR.kernelLaw (n-1) (Ioc 0 n) (HD.G (n-1) n) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [← (HR.gamma_low (n-1) hp).2,HR.given,← S_gammaSucc hn,
    Measure.restrict_map (S_meas n) measurableSet_Iic,Measure.map_apply (S_meas n) measurableSet_Iic,
    cond,Measure.map_smul,F,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem raw_moment (hn : 0 < n) (j : ℕ) :
    Integrable (fun z => S n z ^ j) (cond n) ∧
    (∫ z, S n z ^ j ∂cond n) = HD.G (n-1+j) n / HD.G (n-1) n := by
  have ht := HR.kernel_moment j (n-1) (A:=Ioc 0 n) measurableSet_Ioc Ioc_subset_Ioi_self
    (HD.G_pos (n-1) (by positivity : (0:ℝ)<n))
  have hh : Measurable (fun t : ℝ => t^j) := measurable_id.pow_const _
  rw [← S_cond hn,integrable_map_measure hh.aestronglyMeasurable (S_meas n).aemeasurable,
    integral_map (S_meas n).aemeasurable hh.aestronglyMeasurable] at ht
  exact ht

theorem mean (hn : 0 < n) : (∫ z, S n z ∂cond n) = (n:ℝ)-d n := by
  have h := (raw_moment hn 1).2
  simp only [pow_one] at h
  have hg := HD.G_succ (n-1) (Nat.cast_nonneg (α:=ℝ) n)
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn] at hg
  rw [h,Nat.sub_add_cancel hn,hg,d,QF.dropMean_eq hn (by positivity),sub_div,
    mul_div_cancel_right₀ _ (HD.G_pos _ (by positivity)).ne']

theorem second (hn : 0 < n) :
    (∫ z, S n z^2 ∂cond n) = (n:ℝ)*(n+1)-(2*n+1)*d n := by
  have hd : d n = HD.deficit n n := (HD.low_formula hn (a:=n) (by positivity)).1
  rw [(raw_moment hn 2).2,show n-1+2=n+1 by omega,HD.low_second hn (by positivity),← hd,
    d,QF.dropMean]
  ring

theorem third (hn : 0 < n) :
    (∫ z, S n z^3 ∂cond n) = (n:ℝ)*(n+1)*(n+2)-(3*(n:ℝ)^2+5*n+2)*d n := by
  have h₂ := second hn
  rw [(raw_moment hn 2).2,show n-1+2=n+1 by omega] at h₂
  have h : HD.w (n+2) n = (n:ℝ)^2*HD.w n n := by unfold HD.w;rw [pow_add];ring
  rw [(raw_moment hn 3).2,show n-1+3=n+1+1 by omega,HD.G_succ (n+1) (Nat.cast_nonneg _),h,
    sub_div,mul_div_assoc,h₂,mul_div_assoc,← QF.dropMean_eq hn (by positivity),d]
  push_cast
  ring

end Planar.JH
