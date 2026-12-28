import BBYResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


theorem sharp (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) (r : ℝ) (ht : 0<t) :
    FG.J n s 0*IDE.score n s 0 1 1/2 ≤ max (pos n s r t) (neg n s r t) ∧
    (max (pos n s r t) (neg n s r t) = FG.J n s 0*IDE.score n s 0 1 1/2 ↔
      r=a n s (-c) ∧ t=depth n s (-c)) := by
  obtain ⟨_,_,hp,hm⟩ := split hn hs r ht
  obtain ⟨hl,he⟩ := support hn hs hc hb r t
  have hJ := FG.J_pos hs
  have hu : (cost n s r t + (-c)*shift n s r t)*FG.J n s 0/2 ≤
      max (pos n s r t) (neg n s r t) := by
    rcases le_total 0 (shift n s r t) with h|h
    · refine le_trans ?_ (le_max_left _ _)
      rw [hp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_left h (YJ.flip hc).2.le)) hJ.le) zero_le_two
    refine le_trans ?_ (le_max_right _ _)
    rw [hm]
    have hu := mul_le_mul_of_nonpos_right (YJ.flip hc).1.le h
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hu]) hJ.le) zero_le_two
  refine ⟨le_trans ?_ hu,?_⟩
  · rw [mul_comm (FG.J n s 0)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hJ.le) zero_le_two
  constructor
  · intro h
    apply he.mp
    exact le_antisymm (le_of_mul_le_mul_right (by linarith only [hu,h]) hJ) hl
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,_,h₁,h₂⟩ := optimal hn hs hc hb
  exact (congrArg₂ max h₁ h₂).trans (max_self _)

theorem unique (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃! p : ℝ × ℝ, 0<p.1 ∧ 0<p.2 ∧ Pays n s p.1 p.2 := by
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs (le_refl (0:ℝ)) zero_le_one zero_le_one
  refine ⟨(a n s (-c),depth n s (-c)),⟨a_pos hs (YJ.flip hc),depth_pos hn hs (YJ.flip hc),
    optimal hn hs hc hb⟩,?_⟩
  rintro ⟨r,t⟩ ⟨_,ht,_,_,h₁,h₂⟩
  have he := (sharp hn hs hc hb r ht).2.mp ((congrArg₂ max h₁ h₂).trans (max_self _))
  exact Prod.ext he.1 he.2

end Planar.BBY
