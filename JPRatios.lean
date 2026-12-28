import JPScale
import JPFull

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

theorem v_limit (h : Rate r β) :
    Tendsto (fun j => Real.sqrt (width j) / scale r β j) atTop (𝓝 (v' r β)) := by
  have hr := h.r_pos
  have hp := h.pos
  have ht := ((offset_main hr).div_const ((r:ℝ)*β)).sqrt
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards with j
  rw [scale,← Real.sqrt_div (Nat.cast_nonneg _)]
  congr 1
  have ho := end_pos h j
  unfold endAt at *
  field_simp
  ring

theorem u_limit (h : Rate r β) :
    Tendsto (fun j => Real.sqrt (size r β (width j)) / scale r β j) atTop (𝓝 (u' r β)) := by
  have ht := (size_limit h).sqrt.mul (v_limit h)
  rw [v',mul_one_div] at ht
  apply ht.congr'
  filter_upwards with j
  have hw : 0 < (width j:ℝ) := by exact_mod_cast width_pos j
  rw [Real.sqrt_div' _ hw.le,div_mul_div_comm,mul_comm (Real.sqrt (width j)),
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr hw).ne']

def skew : ℝ := -(Real.sqrt (2/Real.pi))*(4/Real.pi-1)

theorem term_limit (h : Rate r β) : Tendsto
    (fun j => term r β (width j) / (Real.sqrt (width j))^3) atTop (𝓝 skew) := by
  have hz := (QS.sqrt_top.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp width_tendsto)).const_div_atTop 2
  have ht := (JH.third_limit.comp width_tendsto).add ((size_limit h).mul hz)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with j
  change _ / _ + size r β (width j)/width j * (2/Real.sqrt (width j)) = _
  rw [term,add_div,pow_succ (Real.sqrt (width j)) 2,Real.sq_sqrt (Nat.cast_nonneg _),
    div_mul_div_comm,mul_comm (size _ _ _) 2]


end Planar.JP
