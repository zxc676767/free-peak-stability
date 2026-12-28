import BBYAverage
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


def depth (n : ℕ) (s c : ℝ) := (T s (bStar n s c))⁻¹

theorem depth_pos (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    0<depth n s c :=
  inv_pos.mpr (T_pos s (bStar_pos hn hs hc))

theorem slope_depth (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    slope n (depth n s c)=aStar n s c := by
  rw [slope,depth,aStar_eq hn hs,invRad]
  ring

theorem slope_inj (hn : 1<n) : Function.Injective (slope n) := by
  intro t u he
  have hp := sub_pos.mpr (show (1:ℝ)<n by exact_mod_cast hn)
  have h₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  exact mul_right_cancel₀ hp.ne' ((div_left_inj' h₀.ne').mp he)

theorem centered (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hb : IDE.Balance n s c 0 1 1) :
    shift n s (a n s (-c)) (depth n s (-c))=0 := by
  rw [shift,slope_depth hn hs]
  unfold IDE.Balance at hb
  linarith only [hb]

theorem support (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) (r t : ℝ) :
    IDE.score n s 0 1 1 ≤ cost n s r t + (-c)*shift n s r t ∧
      (cost n s r t + (-c)*shift n s r t = IDE.score n s 0 1 1 ↔
        r=a n s (-c) ∧ t=depth n s (-c)) := by
  have hd := YJ.flip hc
  have hf := factor_pos hn hs
  have hr := reduced_pos hn hs
  have h₁ := fee_le (by omega) hs hd zero_le_one (r-q n s)
  have h₂ := fee_le (by omega) hr hd hf.le (slope n t-q n s)
  have e₁ := fee_eq (by omega) hs hd zero_le_one (r-q n s)
  have e₂ := fee_eq (by omega) hr hd hf.le (slope n t-q n s)
  rw [IDE.score_eq hn hs le_rfl zero_le_one zero_le_one hc hb,IDE.payoff,priceStar,cost,shift]
  refine ⟨by linarith only [h₁,h₂],?_⟩
  have ha : factor n s*(a (n-1) (s/(1+s)) (-c)-q (n-1) (s/(1+s))) =
      slope n (depth n s (-c))-q n s := by
    rw [mul_sub,slope_depth hn hs,aStar,ICZ.mean_eq hn hs]
  rw [ha] at e₂
  constructor
  · intro he
    have h₃ := e₁.mp (by linarith only [h₁,h₂,he])
    have h₄ := e₂.mp (by linarith only [h₁,h₂,he])
    exact ⟨by linarith only [h₃],slope_inj hn (by linarith only [h₄])⟩
  rintro ⟨h₃,h₄⟩
  have e₃ := e₁.mpr (by rw [h₃,one_mul])
  have e₄ := e₂.mpr (by rw [h₄])
  linarith only [e₃,e₄]

end Planar.BBY
