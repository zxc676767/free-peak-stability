import TSDCT

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA TG
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

variable {r : ℕ → ℝ}

theorem Reg.cdf (h : Reg u) (hφ : Tendsto φ atTop atTop) (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun j => ∫ y in Iic (r j), shape (φ j) (u (φ j)) y) atTop (𝓝 (TG.H x)) := by
  let V := fun j y => if y ≤ r j then (1:ℝ) else 0
  have hm : ∀ j, Measurable (V j) := fun j => Measurable.ite measurableSet_Iic
    measurable_const measurable_const
  have hb : ∀ᶠ j in atTop, ∀ y, |V j y| ≤ 1+|y| := by
    filter_upwards with j y
    dsimp only [V]
    split <;> simp
    positivity
  have hl : ∀ᵐ y, Tendsto (fun j => V j y) atTop (𝓝 (if y ≤ x then (1:ℝ) else 0)) := by
    filter_upwards [CX.ae_ne_real x] with y hy
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hy with lt|gt
    · filter_upwards [hr.eventually (eventually_gt_nhds lt)] with j hj
      simp only [V,if_pos lt.le,if_pos (le_of_lt hj)]
    filter_upwards [hr.eventually (eventually_lt_nhds gt)] with j hj
    simp only [V,if_neg (not_le.mpr gt),if_neg (not_le.mpr hj)]
  have he (b : ℝ) (Y : ℝ → ℝ) :
      (∫ y, (if y ≤ b then (1:ℝ) else 0)*Y y) = ∫ y in Iic b, Y y := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with y
    simp only [indicator,mem_Iic]
    split <;> simp
  have hlim := h.dct hφ hm hb hl
  simp only [V,he] at hlim
  exact hlim

theorem Reg.centered_tail (h : Reg u) (hφ : Tendsto φ atTop atTop) (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun j => ∫ y in Ioi (r j),
      (y-TS.shift (φ j) (u (φ j)))*shape (φ j) (u (φ j)) y) atTop (𝓝 (TG.G x)) := by
  let b := fun j => TS.shift (φ j) (u (φ j))
  have hx : Tendsto b atTop (𝓝 0) := h.shift.comp hφ
  let V := fun j y => if r j < y then y-b j else 0
  have hm : ∀ j, Measurable (V j) := fun j => Measurable.ite measurableSet_Ioi
    (measurable_id.sub measurable_const) measurable_const
  have hb : ∀ᶠ j in atTop, ∀ y, |V j y| ≤ 1+|y| := by
    have e := hx.abs
    rw [abs_zero] at e
    filter_upwards [e.eventually (eventually_lt_nhds one_pos)] with j hj y
    dsimp only [V]
    split
    · exact (abs_sub _ _).trans (by linarith)
    rw [abs_zero];positivity
  have hl : ∀ᵐ y, Tendsto (fun j => V j y) atTop (𝓝 (if x < y then y else 0)) := by
    filter_upwards [CX.ae_ne_real x] with y hy
    rcases lt_or_gt_of_ne hy with lt|gt
    · rw [if_neg (not_lt.mpr lt.le)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (eventually_gt_nhds lt)] with j hj
      simp [V,not_lt.mpr hj.le]
    rw [if_pos gt]
    have e := tendsto_const_nhds (x:=y) |>.sub hx
    rw [sub_zero] at e
    apply e.congr'
    filter_upwards [hr.eventually (eventually_lt_nhds gt)] with j hj
    simp [V,hj]
  have hlim := h.dct hφ hm hb hl
  have he (a : ℝ) (Y L : ℝ → ℝ) :
      (∫ y, (if a < y then L y else 0)*Y y) = ∫ y in Ioi a, L y * Y y := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with y
    simp only [indicator,mem_Ioi]
    split <;> simp
  simp only [V,he x TG.G (fun y => y),show ∀ j, (∫ y, (if r j < y then y-b j else 0)*shape (φ j) (u (φ j)) y) = (∫ y in Ioi (r j), (y-b j)*shape (φ j) (u (φ j)) y) from fun j => he _ _ (fun y => y-b j),id_eq,TG.tail] at hlim
  exact hlim

end Planar.TS
