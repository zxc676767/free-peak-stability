import JXTaylor
import AnalyticHeightLaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Cap (harmonicA harmonicB falling)
open Asymptotics
variable {p : ℝ}

theorem joint_coeff (n j : ℕ) (p : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => Cap.coeff n j z.1) (p,0) := by
  unfold Cap.coeff
  refine AnalyticAt.fun_div ?_ analyticAt_const (by positivity)
  exact Finset.analyticAt_prod _ (fun _ _ =>
    (analyticAt_fst.fun_add analyticAt_const).fun_sub analyticAt_const)

theorem joint_log (n : ℕ) (p : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => Real.log (Cap.P n z.2 z.1)) (p,0) := by
  have ha : AnalyticAt ℝ (fun z : ℝ × ℝ => Cap.P n z.2 z.1) (p,0) := by
    unfold Cap.P
    exact Finset.analyticAt_sum _ (fun j _ =>
      (joint_coeff n j p).fun_mul (analyticAt_snd.fun_pow j))
  exact AnalyticAt.comp' (f := fun z : ℝ × ℝ => Cap.P n z.2 z.1) (x := (p,0))
    (Height.log_analytic (show 0 < Cap.P n 0 p by simp [base])) ha

theorem joint_remainder (n : ℕ) (p : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => remainder n z.2 z.1) (p,0) := by
  have h₁ : AnalyticAt ℝ (fun z : ℝ × ℝ => Real.log (1+z.2)) (p,0) :=
    AnalyticAt.comp' (f := fun z : ℝ × ℝ => 1+z.2) (x := (p,0))
      (Height.log_analytic (show 0 < 1+(0:ℝ) by norm_num))
      (analyticAt_const.fun_add analyticAt_snd)
  exact ((joint_log n p).fun_sub ((analyticAt_fst.fun_add analyticAt_const).fun_mul h₁)).fun_add
    ((joint_coeff n (n+1) p).fun_mul (analyticAt_snd.fun_pow (n+1)))

theorem curvature_ratio (hp : -1 < p) (n : ℕ) :
    deriv (deriv (fun u => u * falling n u)) p / falling n p =
    2*harmonicA n p + p*(harmonicA n p^2-harmonicB n p) := by
  have he : deriv (fun u => u * falling n u) =ᶠ[𝓝 p] fun u =>
      falling n u * (1 + u*harmonicA n u) := by
    filter_upwards [eventually_gt_nhds hp] with u hu
    rw [((hasDerivAt_id' u).mul (Cap.falling_deriv hu n)).deriv]
    ring
  have hf := (Cap.falling_deriv hp n).mul
    (((hasDerivAt_id' p).mul (Cap.harmonicA_deriv hp n)).const_add 1)
  rw [he.deriv_eq,hf.deriv,div_eq_iff (Cap.cap_falling_pos hp n).ne']
  ring

/-- Recover the curvature conclusion directly from the second-order
remainder estimate, for every sufficiently small positive plateau. -/
theorem curvature_by_taylor (hp : p ∈ Ioo (-1:ℝ) 0) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ c : ℝ in 𝓝[>] 0,
      0 < deriv (deriv (fun u => Real.log (Cap.P n c u))) p := by
  filter_upwards [Cap.coeff_second_eventually_neg hp] with n hn
  change deriv (deriv (omitted n)) p < 0 at hn
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp (taylor_two n p)
  have hδ := div_pos (neg_pos.mpr hn) hC
  filter_upwards [self_mem_nhdsWithin,hb,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with c hc hm hδ'
  change 0 < c at hc
  have hP := Cap.normalized_positive n hc hp.1
  have h₂ := ((contDiff_succ_iff_deriv (n:=1)).mp (series_smooth n c)).2.2
  have hlog := log_second (f:=Cap.P n c)
    (Eventually.of_forall ((series_smooth n c).differentiable (by norm_num)))
    (h₂.differentiable le_rfl _) hP
  rw [second_jet hP,jetTwo,← hlog.deriv,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (pow_pos hc _),pow_succ c (n+1)] at hm
  have hneg := (abs_le.mp hm).1
  linarith only [hneg,mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hδ') (pow_pos hc (n+1))]

end Planar.JX
