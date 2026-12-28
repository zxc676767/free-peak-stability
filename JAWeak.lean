import JHWeak
import JHNormal
import JHBound
import QEGamma

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open JH QC
def probe (a b y : ℝ) := Phi (a-b*y)
def average (n : ℕ) (a b : ℝ) := ∫ z, probe a b (U n z) ∂cond n

theorem probe_cont (a b : ℝ) : Continuous (probe a b) :=
  QS.Phi_cont.comp (show Continuous (fun y => a-b*y) by fun_prop)

theorem probe_int (n : ℕ) (a b : ℝ) : Integrable (fun z => probe a b (U n z)) (cond n) := by
  letI := cond_all n
  exact (integrable_const (1:ℝ)).mono'
    ((probe_cont _ _).measurable.comp (U_meas n)).aestronglyMeasurable
      (Eventually.of_forall fun _ => QE.norm_Phi _)

theorem average_limit (a b : ℝ) :
    Tendsto (fun n => average n a b) atTop (𝓝 (∫ x, probe a b x ∂half)) := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨probe a b,probe_cont a b⟩ 2 (by
      intro x y
      rw [Real.dist_eq]
      apply (abs_sub _ _).trans
      rw [show (2:ℝ) = 1+1 by norm_num]
      apply add_le_add <;> rw [← Real.norm_eq_abs] <;> exact QE.norm_Phi _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp JH.weak f
  apply h.congr'
  filter_upwards with n
  change (∫ x, probe a b x ∂(cond n).map (U n)) = _
  rw [integral_map (U_meas n).aemeasurable (probe_cont a b).aestronglyMeasurable]
  rfl

theorem U_int (hn : 0 < n) : Integrable (U n) (cond n) := by
  letI := cond_all n
  exact ((S_int hn).sub (integrable_const _)).div_const _

theorem U_abs (hn : 0 < n) :
    (∫ z, |U n z| ∂cond n) = d n / Real.sqrt n := by
  letI := cond_all n
  have he : ∀ᵐ z ∂cond n, S n z ≤ (n:ℝ) := by
    unfold JH.cond
    exact Measure.ae_smul_measure (ae_restrict_mem (μ:=QP.raw n)
      (measurableSet_le (S_meas n) measurable_const)) _
  have eq : (fun z => |U n z|) =ᵐ[cond n] fun z => -U n z := by
    filter_upwards [he] with z hz
    exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (Real.sqrt_nonneg _))
  rw [integral_congr_ae eq,integral_neg]
  unfold U
  rw [integral_div,integral_sub (S_int hn) (integrable_const _),mean hn]
  simp [neg_div]

end Planar.JA
