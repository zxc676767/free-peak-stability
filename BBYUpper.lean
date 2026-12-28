import BBYModulus
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


theorem envelope (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) (r : ℝ) (ht : 0<t) :
    0≤excess n s r t ∧ excess n s r t ≤ 2*distance n s (-c) r t := by
  constructor
  · have he := (sharp hn hs hc hb r ht).1
    rw [excess,sub_nonneg,le_div_iff₀ (FG.J_pos hs)]
    linarith only [he]
  have he := (support hn hs hc hb (a n s (-c)) (depth n s (-c))).2.mpr ⟨rfl,rfl⟩
  have hz := centered hn hs hb
  rw [hz,mul_zero,add_zero] at he
  have ha := YF.fee_lipschitz (by omega) hs 1 (r-q n s) (a n s (-c)-q n s)
  have hh := YF.fee_lipschitz (by omega) (reduced_pos hn hs) (factor n s)
    (slope n t-q n s) (slope n (depth n s (-c))-q n s)
  rw [sub_sub_sub_cancel_right] at ha hh
  have hΔ : shift n s r t = (r-a n s (-c)) + (slope n t-slope n (depth n s (-c))) := by
    unfold shift at hz ⊢
    linarith only [hz]
  have hΔ' := abs_add_le (r-a n s (-c)) (slope n t-slope n (depth n s (-c)))
  rw [charge hn hs r ht,hΔ,distance,←slope_depth hn hs]
  unfold cost at he ⊢
  linarith only [ha,hh,hΔ',he]

end Planar.BBY
