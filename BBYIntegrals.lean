import BBYAverage
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


def pos (n : ℕ) (s r t : ℝ) := ∫ y in Ioi (0:ℝ), above n s r t y

def neg (n : ℕ) (s r t : ℝ) := ∫ y in Ioi (0:ℝ), below n s r t y

theorem split (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r : ℝ) (ht : 0<t) :
    IntegrableOn (above n s r t) (Ioi (0:ℝ)) ∧
    IntegrableOn (below n s r t) (Ioi (0:ℝ)) ∧
    pos n s r t = (cost n s r t+shift n s r t)*FG.J n s 0 / 2 ∧
    neg n s r t = (cost n s r t-shift n s r t)*FG.J n s 0 / 2 := by
  obtain ⟨h₁,e₁⟩ := added hn hs r ht
  obtain ⟨h₂,e₂⟩ := subtracted hn hs r t
  have hi : IntegrableOn (above n s r t) (Ioi (0:ℝ)) := by
    refine ((h₁.add h₂).div_const 2).congr ?_
    filter_upwards with y
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have hj : IntegrableOn (below n s r t) (Ioi (0:ℝ)) := by
    refine ((h₁.sub h₂).div_const 2).congr ?_
    filter_upwards with y
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  simp only [Pi.add_apply,Pi.sub_apply,integral_add hi hj,integral_sub hi hj] at e₁ e₂
  refine ⟨hi,hj,?_⟩
  rw [pos,neg]
  constructor <;> linarith only [e₁,e₂]

theorem pays (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (ht : 0<t)
    (hc : cost n s r t = IDE.score n s 0 1 1) (hz : shift n s r t = 0) :
    Pays n s r t := by
  obtain ⟨hi,hj,e₁,e₂⟩ := split hn hs r ht
  rw [hc,hz,add_zero,mul_comm] at e₁
  rw [hc,hz,sub_zero,mul_comm] at e₂
  exact ⟨hi,hj,e₁,e₂⟩

end Planar.BBY
