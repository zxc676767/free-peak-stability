import JHHalf
import QIWeak

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem cond_all (n : ℕ) : IsProbabilityMeasure (cond n) := by
  cases n with
  | zero =>
    have he : cond 0 = raw 0 := by simp [cond,F,S]
    rw [he]
    infer_instance
  | succ n => exact cond_prob (Nat.succ_pos n)

theorem U_prob (n : ℕ) : IsProbabilityMeasure ((cond n).map (U n)) := by
  letI := cond_all n
  exact isProbabilityMeasure_map (U_meas n).aemeasurable

theorem weak :
    Tendsto (fun n => asProb ((cond n).map (U n)) (U_prob n)) atTop
      (𝓝 (asProb half half_prob)) := by
  apply weak_of_cdf
  intro t
  apply (half_cdf t).congr'
  filter_upwards with n
  rw [map_measureReal_apply (U_meas n) measurableSet_Iic]
  rfl

end Planar.JH
