import BDSBase
import BBYRay

noncomputable section
open scoped Classical
namespace Planar.BDS
variable {N : ℕ} {h v A r t X : ℝ}

theorem difference (N : ℕ) (h v A : ℝ) :
    plus N h v A - minus N h v A = A-v-depth h v/N := by
  rw [plus,minus]
  rcases le_total v A with hv|hv
  · rw [max_eq_left (sub_nonneg.mpr hv),max_eq_right (sub_nonpos.mpr hv)]
    ring
  rw [max_eq_right (sub_nonpos.mpr hv),max_eq_left (sub_nonneg.mpr hv)]
  ring

theorem ordinary_sum (hd : depth h v=0) (N : ℕ) (A : ℝ) :
    plus N h v A + minus N h v A = |A-v| := by
  rw [plus,minus,hd,zero_mul,zero_mul,zero_div,sub_zero,add_zero]
  rcases le_total v A with hv|hv
  · rw [max_eq_left (sub_nonneg.mpr hv),max_eq_right (sub_nonpos.mpr hv),
      abs_of_nonneg (sub_nonneg.mpr hv),add_zero]
  rw [max_eq_right (sub_nonpos.mpr hv),max_eq_left (sub_nonneg.mpr hv),
    abs_of_nonpos (sub_nonpos.mpr hv),zero_add,neg_sub]

theorem cap_power (hn : 1<N) (ht : 0<t) (X : ℝ) :
    X*(X/t)^(N-1) = t*(X/t)^N := by
  calc
    _ = (t*(X/t))*(X/t)^(N-1) := by rw [mul_div_cancel₀ _ ht.ne']
    _ = t*((X/t)^(N-1)*(X/t)) := by ring
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]

theorem contact_sum (hn : 1<N) (hr : r<0) (ht : 0<t) (hx : 0<X) :
    plus N 0 (r*t) (r*X)+minus N 0 (r*t) (r*X) = (-r)*BBY.cone N t X := by
  have hrt := mul_neg_of_neg_of_pos hr ht
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  dsimp only [plus,minus,depth,fraction,BBY.cone,BBY.slope]
  simp only [hrt,and_true,if_true,if_pos rfl,max_eq_left (neg_nonneg.mpr hrt.le),
    mul_div_mul_left _ _ hr.ne,max_eq_right (div_pos hx ht).le]
  rcases le_total X t with hh|hh
  · have he := mul_le_mul_of_nonpos_left hh hr.le
    rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he),
      min_eq_right ((div_le_one ht).mpr hh),cap_power hn ht]
    field_simp
    ring
  have he := mul_le_mul_of_nonpos_left hh hr.le
  rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he),
    min_eq_left ((one_le_div ht).mpr hh),one_pow,one_pow]
  field_simp
  ring

end Planar.BDS
