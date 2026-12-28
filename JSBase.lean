import VSharp
import FGVolume

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


structure Cross (s u v : ℝ) (F G : ℝ → ℝ) : Prop where
  left : 0 < u
  right : u < v
  first : Arc s F
  second : Arc s G
  lo : F u=G u
  hi : F v=G v
  bends : V.Cmp.Bends s (fun x => F x-G x)

namespace Cross
variable (h : Cross s u v F G)
include h

theorem below (hx : 0<x) (hxu : x<u) : F x ≤ G x := by
  have he := h.bends x u v hx hxu h.right
  dsimp only at he
  rw [h.hi,h.lo,sub_self,sub_self,mul_zero,mul_zero,add_zero] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (sub_pos.mpr (T_strict s h.right)))

theorem above (hvx : v<x) : F x ≤ G x := by
  have he := h.bends u v x h.left h.right hvx
  dsimp only at he
  rw [h.lo,h.hi,sub_self,sub_self,mul_zero,mul_zero,zero_add] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (sub_pos.mpr (T_strict s h.right)))

theorem middle (hu : u≤x) (hv : x≤v) : G x ≤ F x := by
  rcases hu.eq_or_lt with e|e
  · rw [← e,h.lo]
  rcases hv.eq_or_lt with e'|e'
  · rw [e',h.hi]
  have he := h.bends u x v h.left e e'
  dsimp only at he
  rw [h.lo,h.hi,sub_self,sub_self,mul_zero,mul_zero,zero_add] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (sub_pos.mpr (T_strict s h.right)))

theorem probe_lo (hz : 0<z) (hzx : z<x) (hxu : x<u) : |F x-G x| ≤ |F z-G z| := by
  have he := h.bends z x u hz hzx hxu
  dsimp only at he
  rw [h.lo,sub_self,mul_zero,add_zero] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (h.below (hz.trans hzx) hxu)),
    abs_of_nonpos (sub_nonpos.mpr (h.below hz (hzx.trans hxu))),neg_le_neg_iff]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (T_strict s hxu))
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (T_strict s hzx)).le
    (sub_nonpos.mpr (h.below (hz.trans hzx) hxu))]

theorem probe_hi (hvx : v<x) (hxz : x<z) : |F x-G x| ≤ |F z-G z| := by
  have he := h.bends v x z (h.left.trans h.right) hvx hxz
  dsimp only at he
  rw [h.hi,sub_self,mul_zero,zero_add] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (h.above hvx)),
    abs_of_nonpos (sub_nonpos.mpr (h.above (hvx.trans hxz))),neg_le_neg_iff]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (T_strict s hvx))
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (T_strict s hxz)).le
    (sub_nonpos.mpr (h.above hvx))]

theorem probe_mid (hu : u≤x) (hv : x≤v) (hul : u<l) (hrv : r<v) (hz : z ∈ Ioo l r) :
    min (T s l-T s u) (T s v-T s r) * |F x-G x| ≤ (T s v-T s u)*|F z-G z| := by
  have huz := hul.trans hz.1
  have hzv := hz.2.trans hrv
  have hy := sub_nonneg.mpr (h.middle hu hv)
  have hw := sub_nonneg.mpr (h.middle huz.le hzv.le)
  rw [abs_of_nonneg hy,abs_of_nonneg hw]
  rcases lt_trichotomy x z with e|e|e
  · have h1 := h.bends x z v (h.left.trans_le hu) e hzv
    dsimp only at h1
    rw [h.hi,sub_self,mul_zero,add_zero] at h1
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (sub_le_sub_left (T_strict s hz.2).le _)) hy).trans
      (h1.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ((T_strict s).monotone hu) _) hw))
  · subst z
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (sub_le_sub_right (T_strict s (hz.1.trans hzv)).le _)) hy
  have h1 := h.bends u z x h.left huz e
  dsimp only at h1
  rw [h.lo,sub_self,mul_zero,zero_add] at h1
  exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
    (sub_le_sub_right (T_strict s hz.1).le _)) hy).trans
    (h1.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ((T_strict s).monotone hv) _) hw))

end Cross
end Planar.JS
