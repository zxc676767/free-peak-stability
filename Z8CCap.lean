import Z8CResult
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}

local notation "J" => Ioc (0:ℝ) 1
open JA
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}

def cap (a u : ℝ) : ℝ := max ((Real.log u+a)/a) 0

theorem cap_meas (a : ℝ) : Measurable (cap a) :=
  ((Real.measurable_log.add_const a).div_const a).max measurable_const

theorem cap_mem (ha : 0 < a) (hu : u ∈ I) : cap a u ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le ((div_le_iff₀ ha).mpr (by
    linarith only [Real.log_nonpos hu.1.le hu.2.le])) zero_le_one⟩

theorem cap_cdf (ha : 0 < a) (hy : t ∈ Icc (0:ℝ) 1) :
    unitM.real {u | cap a u ≤ t} = Real.exp (a*(t-1)) := by
  have h : {u | cap a u ≤ t} ∩ I = Ioc 0 (Real.exp (a*(t-1))) ∩ I := by
    ext u
    by_cases hu : u ∈ I
    · simp only [mem_inter_iff,mem_setOf,cap,max_le_iff,hy.1,and_true,hu,mem_Ioc,hu.1,true_and,
        div_le_iff₀ ha,← Real.log_le_iff_le_exp hu.1]
      constructor <;> intro h <;> linarith
    simp [hu]
  have he : Ioc 0 (Real.exp (a*(t-1))) ⊆ J := Ioc_subset_Ioc le_rfl
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hy.2)))
  rw [unitM,measureReal_restrict_apply (measurableSet_le (cap_meas _) measurable_const),
    h,Measure.real,measure_congr ((ae_eq_refl _).inter Ioo_ae_eq_Ioc),
    inter_eq_left.mpr he,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem cap_moments (ha : 0 < a) :
    Integrable (cap a) unitM ∧ Integrable (fun u => cap a u ^ 2) unitM ∧
    (∫ u,cap a u ∂unitM) = M a ∧
    (∫ u,cap a u^2 ∂unitM) = V a+(M a)^2 := by
  have hm := cap_meas a
  have hr : ∀ᵐ u ∂unitM, cap a u ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using cap_mem ha hu
  have h₁ := layer (w:=fun _ => 1) (F:=fun x => x) continuous_const
    (fun x => hasDerivAt_id' x) rfl hm hr
  have h₂ := layer (w:=fun x => 2*x) (F:=fun x => x^2) (by fun_prop)
    (fun x => by simpa using (hasDerivAt_id' x).pow 2) (by norm_num) hm hr
  refine ⟨?_,?_,?_,?_⟩
  · apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hr] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg hu.1];exact hu.2
  · apply (integrable_const (1:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [hr] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hu.1 hu.2
  · rw [h₁,← integral₁ ha]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [one_mul, cap_cdf ha (Ioc_subset_Icc_self hy)]
  rw [h₂,← integral₂ ha,sub_add_cancel]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  simp only [cap_cdf ha (Ioc_subset_Icc_self hy)]

theorem Mpos (ha : 0 < a) : 0 < M a :=
  div_pos (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ha.ne')]) ha

end Planar.Z8C