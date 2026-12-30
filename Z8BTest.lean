import Z8BBracket
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

theorem G_bracket :
    TG.G (z probe) ∈ Icc (0.98792070521127:ℝ) 0.98792070521129 := by
  constructor
  · refine le_trans ?_ (G_antitone (z_nn probe) (by norm_num : (0.15590280522447:ℝ) ∈ Ici 0)
      z_bracket.2)
    rw [TG.G]
    have ht := Real.exp_bound (x:=-(0.15590280522447^2)/2)
      (by norm_num [abs_div,abs_neg]) (by decide : 0 < 7)
    norm_num [abs_div,abs_neg,Finset.sum_range_succ,Nat.factorial] at ht ⊢
    linarith only [(abs_le.mp ht).1]
  refine le_trans (G_antitone (by norm_num : (0.15590280522446:ℝ) ∈ Ici 0)
    (z_nn probe) z_bracket.1) ?_
  rw [TG.G]
  have ht := Real.exp_bound (x:=-(0.15590280522446^2)/2)
    (by norm_num [abs_div,abs_neg]) (by decide : 0 < 7)
  norm_num [abs_div,abs_neg,Finset.sum_range_succ,Nat.factorial] at ht ⊢
  linarith only [(abs_le.mp ht).2]

theorem test_bracket : test probe ∈ Icc (2.506628274620:ℝ) 2.506628274622 := by
  have hv := Real.sqrt_pos.mpr (vv_pos probe_pos)
  have h₁ := pow_le_pow_left₀ (by norm_num) v_bracket.1 3
  have h₂ := pow_le_pow_left₀ hv.le v_bracket.2 3
  rw [mem_Icc,test,velocity,div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hv 3),div_le_iff₀ (pow_pos hv 3)]
  constructor
  · linarith only [h₂,mul_le_mul even_bracket.1 G_bracket.1
       (by norm_num) (even_pos probe_pos).le]
  · linarith only [h₁,mul_le_mul even_bracket.2 G_bracket.2
       (G_pos _).le (by norm_num)]

end Planar.Z8B
