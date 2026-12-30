import Z8BMinorant
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

theorem G_octic (ha : 0 ≤ a) : TG.G a ≤ 1-a^2/2+a^4/8-a^6/48+a^8/384 := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => 1-t^2/2+t^4/8-t^6/48+t^8/384-TG.G t)
      (u*(TG.G u-(1-u^2/2+u^4/8-u^6/48))) u := by
    have h := hasDerivAt_id' u
    convert (((((((h.pow 2).div_const 2).const_sub 1).add
      ((h.pow 4).div_const 8)).sub ((h.pow 6).div_const 48)).add
      ((h.pow 8).div_const 384)).sub (G_deriv u)) using 1
    norm_num
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt ha (fun u _ => hd u)
  rw [G_zero] at he
  linarith only [he,mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr (G_sextic hu.1))) ha]

def upperPoly (t : ℝ) := approx t + t^9/3456

theorem H_upper (ha : 0 ≤ a) : H a ≤ K/2 + upperPoly a := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => upperPoly t - H t)
      ((1-u^2/2+u^4/8-u^6/48+u^8/384)-TG.G u) u := by
    have h := hasDerivAt_id' u
    convert (((((h.sub ((h.pow 3).div_const 6)).add
      ((h.pow 5).div_const 40)).sub ((h.pow 7).div_const 336)).add
      ((h.pow 9).div_const 3456)).sub (H_deriv u)) using 1
    norm_num
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt ha (fun u _ => hd u)
  rw [H_zero,show upperPoly 0 = 0 by norm_num [upperPoly,approx]] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr (G_octic hu.1)) ha]

theorem normal_lower (ha : 0 ≤ a) :
    1/2 - upperPoly a / K ≤ Phi (-a) := by
  rw [Phi,H_neg,le_div_iff₀ K_pos,sub_mul,div_mul_cancel₀ _ K_pos.ne']
  linarith only [H_upper ha]

end Planar.Z8B
