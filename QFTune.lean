import QFUpper
import QFContinuous

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.QF
open BP HD
variable {n : ℕ} {a b β M : ℝ}


/-- A fixed square-root window suffices simultaneously for all dimensions. -/
theorem tuned (hn : 0 < n) (hβ : β ∈ Ioo (0:ℝ) 1)
    (hM : 1 ≤ M) (hm : 27 ≤ (1-β)*M^2) :
    ∃ a ∈ Icc β (n + M * Real.sqrt (n:ℝ)), BP.var n (BP.low 0 a) = β*n ∧
        width n a ≤ (M+1)*Real.sqrt (n:ℝ) := by
  have hm' := le_trans zero_le_one hM
  have h : β ≤ n + M*Real.sqrt (n:ℝ) :=
    (hβ.2.le.trans (show (1:ℝ) ≤ n by exact_mod_cast hn)).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨a,ha,hv⟩ := vary hn hβ.1 h (upper_variance hn hM hm)
  exact ⟨a,ha,hv,width_small hn (hβ.1.trans_le ha.1) hm' ha.2⟩

theorem factor (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 1 ≤ M ∧ 27 ≤ (1-β)*M^2 := by
  have hp := sub_pos.mpr hβ.2
  refine ⟨1+Real.sqrt (27/(1-β)),le_add_of_nonneg_right (Real.sqrt_nonneg _),?_⟩
  rw [← div_le_iff₀' hp]
  nlinarith [Real.sq_sqrt (show 0 ≤ 27/(1-β) by positivity),Real.sqrt_nonneg (27/(1-β))]

end Planar.QF
