import Z8DBox
import Z8DVariance
import Z8DSign
import Z8DMonotone
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


theorem pos_reduce {T x v : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : 0 < x) (hxp : x ≤ p)
    (hT : 1 < T) (hl : T ≤ L) (hy : 0 ≤ y) (_hv : 0 ≤ v)
    (hz : v^2 * (1+2*(1-x)/x*(T/(T-1))^2) ≤ 1)
    (he : 1 ≤ y^2 * (1+2*(1-p)/p*(L/(L-1))^2)) : v ≤ y := by
  have hL := hT.trans_le hl
  have hq := sub_pos.mpr hp'
  have hr := sub_pos.mpr (hxp.trans_lt hp')
  have ht := sub_pos.mpr hT
  have hu := sub_pos.mpr hL
  have hm : 2*(1-p)/p ≤ 2*(1-x)/x :=
    div_le_div₀ (by positivity) (by linarith) hx hxp
  have hh : L/(L-1) ≤ T/(T-1) := by
    rw [div_le_div_iff₀ hu ht]
    linarith only [hl]
  have hv' := pow_le_pow_left₀ (div_nonneg ((zero_lt_one.trans hL).le) hu.le) hh 2
  have hd := add_le_add (le_refl (1:ℝ)) (mul_le_mul hm hv' (sq_nonneg _) (by positivity))
  have hd' : 0 < 1+2*(1-p)/p*(L/(L-1))^2 := by positivity
  apply le_of_sq_le_sq _ hy
  apply le_of_mul_le_mul_right _ hd'
  exact le_trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg v)).trans hz) he

theorem neg_reduce
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hm : h ≤ m) (ht : t ≤ h)
    (hd : 0 < a) (hd' : a ≤ b)
    (he : u^2*b ≤ (m-h)^2) (hz : (m-t)^2 ≤ v^2*a) : u ≤ v := by
  have hl : (m-h)^2 ≤ (m-t)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hm) (sub_le_sub_left ht m) 2
  apply le_of_sq_le_sq _ hv
  apply le_of_mul_le_mul_right _ hd
  exact (mul_le_mul_of_nonneg_left hd' (sq_nonneg u)).trans
    (he.trans (hl.trans hz))

theorem low_q {p₀ L₀ u₀ : ℝ} (hp : p < 1)
    (hp₀ : p₀ ≤ p) (hl : L < 1) (hl₀ : L₀ ≤ L)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u)
    (hC : 0 ≤ C) (he : C*u ≤ (1-p)*(1-L)) :
    C ≤ (1-p₀)*max 0 (1-L₀)/u₀ := by
  rw [le_div_iff₀ hu₀]
  exact (mul_le_mul_of_nonneg_left hu hC).trans (he.trans
    (mul_le_mul (sub_le_sub_left hp₀ 1)
      ((sub_le_sub_left hl₀ 1).trans (le_max_right _ _))
      (sub_nonneg.mpr hl.le) (sub_nonneg.mpr (hp₀.trans hp.le))))

end Planar.Z8D