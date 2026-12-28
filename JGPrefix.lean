import JGCenter
import JHBound
import JHCdf

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

/-- The error bound is uniform simultaneously in prefix and block lengths. -/
theorem prefix_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (h : k ≤ n), 0 < k →
    |var h - ((k:ℝ)-JH.δ n*k^2/n)| ≤ C * Real.sqrt k := by
  obtain ⟨c,hc,hl⟩ := F_lb
  let M := 4 / Real.exp 2 / c
  have hM : 0 < M := by unfold M;positivity
  refine ⟨3+2*M,by positivity,?_⟩
  intro n k h hk
  have hn := hk.trans_le h
  have hk' : 0 < (k:ℝ) := by positivity
  have hr : 0 < Real.sqrt k := by positivity
  have hm : varL h ≤ M := (cL_two hn h).2.trans
    (div_le_div_of_nonneg_left (by positivity) hc (hl n hn))
  have hu : |var h - varS h| ≤ Real.sqrt k + (Real.sqrt k+1)*M := by
    refine (log_var_bound hn h hr).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hm
      (by positivity)))
    refine (mul_le_mul_of_nonneg_left (varS_le hk h) (inv_nonneg.mpr hr.le)).trans_eq ?_
    rw [inv_mul_eq_div,div_eq_iff hr.ne', Real.mul_self_sqrt hk'.le]
  have hs : |varS h - mainTerm n k| ≤ 2*Real.sqrt k := by
    rw [varS_formula hk h,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (loss_nn hn h)]
    exact loss_le hk h
  have hr' : 1 ≤ Real.sqrt k := by
    rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  refine (abs_sub_le (var h) (varS h) (mainTerm n k)).trans ?_
  linarith only [hu,hs,mul_le_mul_of_nonneg_right hr' hM.le]

end Planar.JG
