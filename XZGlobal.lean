import XZShape
import XZEnds

noncomputable section
open Set Filter Real
open scoped Topology
namespace Planar.XZ
variable {x y r a : ℝ}

theorem bound_large (hx : 1<x) : 0≤G x := by
  rcases le_or_gt 0 (H x) with h|h
  · obtain ⟨t,ht,ht'⟩ := first_bound hx
    exact ht'.trans (increasing h ht (right_mem_Ioc.mpr hx) ht.2)
  by_contra! hn
  have hp := neg_pos.mpr hn
  let y := x+4/(-G x)
  have hxy : x<y := lt_add_of_pos_right _ (by positivity)
  have hy := hx.trans hxy
  have hb := (last_bound hy).trans (decreasing hx h left_mem_Ici (mem_Ici.mpr hxy.le) hxy.le)
  have he : 4/(-G x)<y+1 := by unfold y;linarith only [hx]
  have hm : 0<y+1 := by linarith only [hy]
  have hq : 4/(y+1)< -G x := by
    rw [div_lt_iff₀ hm,mul_comm]
    exact (div_lt_iff₀ hp).mp he
  linarith only [hq,hb]

theorem reciprocal (hx : 0<x) (hne : x≠1) : G x⁻¹ = G x := by
  have hp := P_pos hx
  have h₁ : P x⁻¹/(5*(x⁻¹)^4) = (P x/(5*x^4))*x^4 := by unfold P; field_simp; ring
  have h₂ : x^2-1≠0 := by
    rw [show x^2-1=(x-1)*(x+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)
  have h₃ : (x⁻¹)^2-1 = -(x^2-1)/x^2 := by field_simp
  rw [G,G,h₁,log_mul (by positivity) (by positivity),log_pow,log_inv,h₃,div_div_eq_mul_div,div_neg]
  push_cast
  field_simp
  ring

theorem log_bound (hx : 0<x) (hne : x≠1) :
    exp (4*log x/(x^2-1)) ≤ P x/(5*x^4) := by
  have hp := P_pos hx
  rw [← le_log_iff_exp_le (by positivity),←sub_nonneg]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [show log (P x/(5*x^4))-4*log x/(x^2-1)=G x from rfl,←reciprocal hx hne]
    exact bound_large ((one_lt_inv₀ hx).mpr h)
  exact bound_large h

end Planar.XZ
