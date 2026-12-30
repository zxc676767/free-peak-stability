import Z8CRem
import Z8AWeak
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}
variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ} 

def Weak (g : ∀ j, Space (N j) → ℝ) (a : ℝ) :=
  ∀ x ≠ edge a, Tendsto (fun i => QC.cdf (g i) x) atTop
    (𝓝 (unitM.real {u | extremal a u ≤ x}))

theorem ext_meas (a : ℝ) : Measurable (extremal a) :=
  measurable_const.add (measurable_const.mul (cap_meas _))

theorem atom_free (ha : 0 < a) (ht : t ≠ edge a) :
    ∀ᵐ u ∂unitM, extremal a u ≠ t := by
  let z := Real.exp (a*((t-edge a)*Real.sqrt (V a))-a)
  have hν : unitM ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hn : ∀ᵐ u ∂unitM, u ∉ ({z} : Set ℝ) :=
    measure_zero_iff_ae_nmem.mp (hν (measure_singleton z))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hn] with u hu hz
  intro he
  unfold extremal cap at he
  rcases le_total ((Real.log u+a)/a) 0 with h|h
  · rw [max_eq_right h,mul_zero,add_zero] at he
    exact ht he.symm
  rw [max_eq_left h] at he
  apply hz
  rw [mem_singleton_iff]
  have hp := Real.sqrt_pos.mpr (Vpos ha)
  unfold z
  have eq : a*((t-edge a)*Real.sqrt (V a))-a = Real.log u := by
    rw [← he]
    field_simp
    ring
  rw [eq,Real.exp_log hu.1]

theorem q_cdf (hf : Law 0 f) (x : ℝ) :
    (∫ u, {u | quantile (Z8A.law f) u ≤ x}.indicator (1 : ℝ → ℝ) u ∂unitM) =
    QC.cdf f x := by
  letI := Z8A.prob hf
  rw [integral_indicator_one (measurableSet_le (quantile_meas _) measurable_const),
    ← Z8A.cdf_eq hf,cdf_eq_real]
  conv_rhs => rw [← (quantile_mp (Z8A.law f)).map_eq,
    map_measureReal_apply (quantile_meas _) measurableSet_Iic]
  rfl

theorem weak_of_ae (hf : ∀ i, Law 0 (g i)) (ha : 0 < a)
    (he : ∀ᵐ u ∂unitM, Tendsto (fun j => quantile (Z8A.law (g j)) u) atTop
      (𝓝 (extremal a u))) : Weak g a := by
  intro x hx
  simp_rw [← q_cdf (hf _) x]
  rw [← integral_indicator_one (measurableSet_le (ext_meas a) measurable_const)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro i
    exact (measurable_const.indicator
      (measurableSet_le (quantile_meas _) measurable_const)).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    filter_upwards with u
    simp only [indicator,Pi.one_apply]
    split <;> simp
  filter_upwards [he,atom_free ha hx] with u hu hne
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with h|h
  · filter_upwards [hu.eventually_lt_const h] with j hj
    simp [indicator,Pi.one_apply,h.le,hj.le]
  filter_upwards [hu.eventually_const_lt h] with j hj
  simp [indicator,Pi.one_apply,not_le.mpr h,not_le.mpr hj]

theorem weak_of_maximal (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hk : Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a))) : Weak g a := by
  intro t ht
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨l,_,he⟩ := extract (g:=fun j => g (ns j)) (fun j => hn _) (fun j => hf _)
    (fun j => hv _) ha hm (hk.comp hns)
  exact ⟨l,weak_of_ae (g:=fun j => g (ns (l j))) (fun j => hf _) ha he t ht⟩

theorem Weak.small (hf : ∀ j, Law 0 (g j)) (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hw : Weak g a) : Tendsto (fun j => BL.variance (g j)) atTop (𝓝 0) :=
  Z8A.variance_zero hf hv ha (one_div_pos.mpr (Real.sqrt_pos.mpr (Vpos ha))) hw

end Planar.Z8C