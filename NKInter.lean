import NKTrial

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def moved (u C t r d : ℝ) := box u ((1+u)*(C-r)) (t+r) (d+r)

theorem moved_mem :
    x ∈ moved u C t r d ↔ -r ≤ x 0+d ∧ x 0+d ≤ t ∧ 0 ≤ x 1 ∧
      x 1 ≤ t+(1+u)*C+(u-1)*(x 0+d)-r := by
  rw [moved,mem_box]
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨by linarith,by linarith,h₃,by linarith⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨by linarith,by linarith⟩,h₃,by linarith⟩

theorem inter_right (hr : 0≤r) (u C t d : ℝ) :
    box u ((1+u)*C) t d ∩ moved u C t r d = box u ((1+u)*C-r) t d := by
  ext x
  rw [mem_inter_iff,moved_mem,mem_box,mem_box]
  constructor
  · rintro ⟨⟨hx,h⟩,_,_,_,hy⟩
    exact ⟨hx,h.1,by linarith⟩
  rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
  exact ⟨⟨⟨hx,hx'⟩,hy,by linarith⟩,by linarith,hx',hy,by linarith⟩

theorem inter_left (hr : r≤0) (u C t d : ℝ) :
    box u ((1+u)*C) t d ∩ moved u C t r d = box u ((1+u)*(C-r)+r) (t+r) (d+r) := by
  ext x
  rw [mem_inter_iff,moved_mem,mem_box,mem_box]
  constructor
  · rintro ⟨⟨_,hy,hy'⟩,h,h',_⟩
    exact ⟨⟨by linarith,by linarith⟩,hy,by linarith⟩
  rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
  exact ⟨⟨⟨by linarith,by linarith⟩,hy,by linarith⟩,by linarith,by linarith,hy,by linarith⟩

theorem move_trial (u a C : ℝ) (htC : 0<t+C) :
    shell (trial u a) (-vec ((1-a)*C)) (t+C) = moved u C t (C-a*(t+C)) (a*t) := by
  rw [trial_shell _ _ _ htC,moved]
  ring_nf

end Planar.NK
