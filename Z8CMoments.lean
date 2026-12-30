import Z8CLayer
import Z8CValue
import Z8BLimit
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}

local notation "J" => Ioc (0:ℝ) 1
variable {p : ∀ n, Space n → ℝ}
def F (p : ∀ n, Space n → ℝ) (n : ℕ) (y : ℝ) :=
  (sampling (p n)).real {x | (n:ℝ)*information (p n) x ≤ y}

structure Limit (p : ∀ n, Space n → ℝ) (a : ℝ) : Prop where
  law : ∀ n, 0 < n → Law 0 (p n)
  lim : ∀ y ∈ J, Tendsto (fun n => F p n y) atTop (𝓝 (Real.exp (a*(y-1))))
  support : ∀ n : ℕ, 0 < n → ∀ᵐ x ∂sampling (p n),
    (n:ℝ)*information (p n) x ∈ Icc (0:ℝ) 1


theorem exists_limit (ha : 0 < a) : ∃ p, Limit p a := by
  obtain ⟨p,h₁,h₂,h₃⟩ := Z8B.realize_limit ha
  exact ⟨p,h₁,h₂,h₃⟩

theorem Limit.converge (H : Limit p a) {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ y in J, w y*(1-F p n y)) atTop
    (𝓝 (∫ y in J, w y*(1-Real.exp (a*(y-1))))) := by
  suffices ht : Tendsto (fun n : ℕ => ∫ y in J, w y*(1-F p (n+1) y)) atTop
      (𝓝 (∫ y in J, w y*(1-Real.exp (a*(y-1))))) from
    (tendsto_add_atTop_iff_nat 1).mp ht
  apply tendsto_integral_of_dominated_convergence (fun y => |w y|)
  · intro n
    have h : Monotone (F p (n+1)) := by
      letI := (H.law _ (Nat.succ_pos n)).sampling_prob
      intro y z hy
      exact measureReal_mono (fun x hx => le_trans hx hy)
    exact (hw.measurable.mul (measurable_const.sub h.measurable)).aestronglyMeasurable
  · exact hw.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro n
    letI := (H.law _ (Nat.succ_pos n)).sampling_prob
    filter_upwards with y
    have hp : 0 ≤ F p (n+1) y := measureReal_nonneg
    have hq : F p (n+1) y ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
    ((tendsto_add_atTop_iff_nat 1).mpr (H.lim y hy)))

theorem Limit.mean (H : Limit p a) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n:ℝ)*BL.mean (p n)) atTop (𝓝 (M a)) := by
  have h := H.converge (w:=fun _ => 1) continuous_const
  simp only [one_mul, integral₁ ha] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scaled (H.law n hn) (H.support n hn)).1.symm

theorem Limit.variance (H : Limit p a) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*BL.variance (p n)) atTop (𝓝 (V a)) := by
  have h := (H.converge (w:=fun y => 2*y) (by fun_prop)).sub ((H.mean ha).pow 2)
  rw [integral₂ ha] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scaled (H.law n hn) (H.support n hn)).2.symm

end Planar.Z8C