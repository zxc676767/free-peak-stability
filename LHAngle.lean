import LHAffine
import LHShift

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

theorem angle (hU : PR.Solid U) (hB : PR.Solid B) (hX : PR.Solid X)
    (hY : PR.Solid Y) (hP : Body P) (hK : Body K)
    (hu' : volume.real U=1) (hb : volume.real B=1)
    (h : Summand K P R) (hR : 0≤R) (he : 0≤e) (hd : 0≤d)
    (hu : mixed U B ∈ Icc 1 (1+e)) (hx : 1-e≤mixed X B) (hy : 1-e≤mixed Y B)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : Above U X Y r) (h₂ : Above B X Y t)
    (hend : (U=X ∧ r=1) ∨ (B=Y ∧ t=0))
    (hD : (r-t)^2*LA.defect X Y ≤ d^2) :
    deviation U B P ≤ d*length B P+(d+Real.sqrt (2*e))*R*length B K+
      14*e*R*mixed B K := by
  have hl := scalar_error hB hb he hu hx hy hr ht h₁ h₂
  have hk := projection hB hX hY hK hb hd hD hl
  have hp := projection hB hX hY hP hb hd hD hl
  have hm := root_projection hU hB hK hu' hb he hu
  have h₃ := error_transfer hU hB hX hY hP h hR h₁ h₂ hend
  have hn := abs_sub (mixed U K-mixed B K) ((r-t)*(mixed X K-mixed Y K))
  have ha := mul_le_mul_of_nonneg_left (h.bound hB) he
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (hn.trans (add_le_add hm hk)) hR)
  unfold error at h₄
  unfold deviation at hm ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₄).1,(abs_le.mp h₄).2,ha,
    (abs_le.mp hp).1,(abs_le.mp hp).2]

end Planar.LH
