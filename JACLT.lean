import JASplit
import QSThreshold

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open QC
def budget (A : ℝ) :=
  QG.constant/Real.sqrt (⌊A⌋₊:ℝ) + 1/Real.sqrt (⌊A⌋₊:ℝ)/TG.K +
    (2+2/TG.K) * (1/A)

theorem budget_limit : Tendsto budget atTop (𝓝 0) := by
  have hh := QS.sqrt_top.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_nat_floor_atTop (α:=ℝ)))
  have h := ((hh.const_div_atTop QG.constant).add ((hh.const_div_atTop 1).div_const TG.K)).add
    ((tendsto_id.const_div_atTop (1:ℝ)).const_mul (2+2/TG.K))
  simp only [zero_div,add_zero,mul_zero] at h
  exact h

theorem real_error {A : ℝ} (hA : 1 ≤ A) (t : ℝ) :
    |(center A).real (Iic (Real.sqrt A * t)) - Phi t| ≤ budget A := by
  let m := ⌊A⌋₊
  have hA' := zero_lt_one.trans_le hA
  have hm : 0 < m := Nat.floor_pos.mpr hA
  have hl : (m:ℝ) ≤ A := Nat.floor_le hA'.le
  have hh : A < (m:ℝ) + 1 := Nat.lt_floor_add_one A
  have hg : 0 < Real.sqrt (m:ℝ) := by positivity
  have hf : 0 < Real.sqrt A := by positivity
  let p := Real.sqrt (m:ℝ)/Real.sqrt A
  let s := Real.sqrt A * t/Real.sqrt (m:ℝ)
  have h := split_error hm (show A-(m:ℝ) ∈ Icc 0 1 by constructor <;> linarith) s
  rw [sub_add_cancel,show Real.sqrt (m:ℝ)*s = Real.sqrt A * t from mul_div_cancel₀ _ hg.ne'] at h
  have h' := QS.scale (show 0 ≤ p by unfold p;positivity)
    ((div_le_one hf).mpr (Real.sqrt_le_sqrt hl)) s
  have hp : 1-p^2 ≤ 1/A := by
    rw [show p^2 = (m:ℝ)/A by unfold p;rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hA'.le]]
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hA']
    linarith
  rw [show p*s=t by unfold p s;field_simp;ring] at h'
  apply (abs_sub_le _ (Phi s) _).trans
  apply add_le_add h
  rw [abs_sub_comm]
  have hk := TG.K_pos
  exact h'.trans (mul_le_mul_of_nonneg_left hp (by positivity))

theorem clt {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (t : ℝ) :
    Tendsto (fun n => (center (b n)).real (Iic (Real.sqrt (b n)*t))) atTop (𝓝 (QC.Phi t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (budget_limit.comp hb)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with j hj
  rw [Real.dist_eq]
  exact real_error hj t

end Planar.JA
