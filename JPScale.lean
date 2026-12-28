import JPBudget
import JPLengths
import JHNormal
import JHThird

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

def endAt (r j : ℕ) := offset r (j+1)
def scale (r : ℕ) (β : ℝ) (j : ℕ) := Real.sqrt (β*endAt r j)
def gain (r : ℕ) (β : ℝ) := (r:ℝ)*β-1+2/Real.pi
def u' (r : ℕ) (β : ℝ) := Real.sqrt (gain r β) / Real.sqrt (r*β)
def v' (r : ℕ) (β : ℝ) := 1 / Real.sqrt (r*β)

theorem end_strict (h : Rate r β) : StrictMono (endAt r) :=
  fun _ _ hi => offset_strict h.r_pos (Nat.succ_lt_succ hi)

theorem end_pos (h : Rate r β) (j : ℕ) : 0 < endAt r j := by
  rw [endAt,offset_succ]
  exact Nat.add_pos_right _ (Nat.mul_pos h.r_pos (width_pos j))

theorem scale_sq (h : Rate r β) (j : ℕ) : scale r β j ^ 2 = β*endAt r j :=
  Real.sq_sqrt (mul_nonneg h.pos.le (Nat.cast_nonneg _))

theorem scale_pos (h : Rate r β) (j : ℕ) : 0 < scale r β j :=
  Real.sqrt_pos.mpr (mul_pos h.pos (by exact_mod_cast end_pos h j))

theorem scale_top (h : Rate r β) : Tendsto (scale r β) atTop atTop :=
  QS.sqrt_top.comp (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (end_strict h).tendsto_atTop).const_mul_atTop h.pos)

theorem prev_limit (h : Rate r β) : Tendsto
    (fun j => β * (offset r j:ℝ) / (scale r β j)^2) atTop (𝓝 0) := by
  apply (offset_small h.r_pos).congr'
  filter_upwards with j
  rw [scale_sq h,mul_div_mul_left _ _ h.pos.ne']
  rfl

theorem gain_pos (h : Rate r β) : 0 < gain r β := add_pos (sub_pos.mpr h.lower) (by positivity)

theorem u_mem (h : Rate r β) : u' r β ∈ Ioo 0 1 := by
  have hp := gain_pos h
  have hz := zero_lt_one.trans h.lower
  refine ⟨by unfold u';positivity,(div_lt_one (by positivity)).mpr (Real.sqrt_lt_sqrt hp.le ?_)⟩
  unfold gain
  linarith [(div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three] : (2:ℝ)<Real.pi)]

theorem v_pos (h : Rate r β) : 0 < v' r β :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans h.lower))

theorem normalized (h : Rate r β) :
    (v' r β)^2*(1-2/Real.pi) + (u' r β)^2 = 1 := by
  have hz := zero_lt_one.trans h.lower
  rw [v',u',div_pow,div_pow,Real.sq_sqrt hz.le,Real.sq_sqrt (gain_pos h).le,gain]
  field_simp
  ring

theorem size_limit (_h : Rate r β) :
    Tendsto (fun j => size r β (width j) / width j) atTop (𝓝 (gain r β)) := by
  apply ((JH.δ_limit.comp width_tendsto).const_add ((r:ℝ)*β-1)).congr'
  filter_upwards with j
  rw [size,mul_div_cancel_right₀ _ (by exact_mod_cast (width_pos j).ne' : (width j:ℝ) ≠ 0)]
  rfl

theorem size_top (h : Rate r β) : Tendsto (fun j => size r β (width j)) atTop atTop := by
  have ht := (size_limit h).pos_mul_atTop (gain_pos h)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp width_tendsto)
  apply ht.congr'
  filter_upwards with j
  simp only [Function.comp_apply,div_mul_cancel₀ _ (by exact_mod_cast (width_pos j).ne' : (width j:ℝ) ≠ 0)]

end Planar.JP
