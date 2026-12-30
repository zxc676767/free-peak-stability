import Z8BParameters
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

def probe : ℝ := 0.032062883223

theorem probe_pos : 0 < probe := by norm_num [probe]

theorem pi_bracket : (2.506628274631:ℝ) < K ∧ K < 2.506628274632 := by
  rw [K_eq]
  refine ⟨Real.lt_sqrt_of_sq_lt (by linarith only [Real.pi_gt_d20]),?_⟩
  rw [Real.sqrt_lt (by positivity) (by norm_num)]
  linarith only [Real.pi_lt_d20]

theorem p_bracket :
    atom probe ∈ Icc (0.968445681178662253534:ℝ) 0.968445681178662253536 := by
  have ht := Real.exp_bound (x:=-0.032062883223) (by norm_num [abs_div,abs_neg])
    (by decide : 0 < 11)
  norm_num [atom,probe,abs_div,abs_neg,Finset.sum_range_succ,Nat.factorial] at ht ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  constructor <;> linarith only [hl,hu]

theorem v_bracket :
    Real.sqrt (vv probe) ∈ Icc (0.0032620606212315720:ℝ) 0.0032620606212315730 := by
  have h := vv_pos probe_pos
  have h₁ := pow_le_pow_left₀ (by norm_num) p_bracket.1 2
  have h₂ := pow_le_pow_left₀ (atom_pos _).le p_bracket.2 2
  constructor
  · rw [Real.le_sqrt (by norm_num) h.le]
    rw [vv,show 2*probe = 2*0.032062883223 by rfl]
    linarith only [h₂,p_bracket.2]
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  rw [vv,show 2*probe = 2*0.032062883223 by rfl]
  linarith only [h₁,p_bracket.1]

theorem z_bracket : z probe ∈ Icc (0.15590280522446:ℝ) 0.15590280522447 := by
  have h := Real.sqrt_pos.mpr (vv_pos probe_pos)
  rw [mem_Icc,z,le_div_iff₀ h, div_le_iff₀ h,mv,show probe - 1 = 0.032062883223 - 1 by rfl]
  constructor
  · linarith only [v_bracket.2,p_bracket.1]
  · linarith only [v_bracket.1,p_bracket.2]

theorem even_bracket :
    evenPart probe ∈ Icc (0.00000008807323108386:ℝ) 0.00000008807323108388 := by
  have hx := atom_exp probe
  have hp := Real.exp_pos probe
  have h₁ := mul_le_mul_of_nonneg_right p_bracket.1 hp.le
  have h₂ := mul_le_mul_of_nonneg_right p_bracket.2 hp.le
  rw [evenPart,show Real.exp (-probe)=atom probe by rfl,show probe^2=0.032062883223^2 by rfl]
  constructor
  · linarith only [p_bracket.1,hx,h₂]
  · linarith only [p_bracket.2,hx,h₁]

end Planar.Z8B
