import XYResult
import PXNormals

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

open PX
variable {A : Set KG.E} {S : KG.Profile A} {d p k g l : ℝ}

/-- For a collapsed price interval, the shortest edge and the slope of
the two parallel face lengths determine all remaining geometry. -/
def Rigid (S : KG.Profile A) (t u : ℝ) :=
  trapezoid S ∧ ((t=S.left ∧ 0<size S 0 ∧ size S 1/size S 0=u) ∨
    (t=S.left+S.width ∧ 0<size S 1 ∧ size S 0/size S 1=u))

theorem ratio (hk : 0<k) (hp : k<p) (he : p^2=g*k) : p/k=g/p := by
  rw [div_eq_div_iff hk.ne' (hk.trans hp).ne',← sq,he]

theorem ordered_eq (hk : 0<k) (hp : k<p) (he : p^2=g*k)
    (h : Ordered S d p k g l r) :
    trapezoid S ∧ 0<l ∧ r/l=p/k ∧ d=(p+g)*l ∧ d=(p+k)*r := by
  obtain ⟨hl,_,_,_,⟨h₁,h₂⟩,ha,hb⟩ := h
  have hh := ratio hk hp he
  have hr := le_antisymm (h₂.trans_eq hh.symm) h₁
  exact ⟨(ha.mp hr).1,hl,hr,(hb.mp (hr.trans hh)).2,(ha.mp hr).2⟩

theorem rigid_iff (hv : volume.real A=1) (hk : 0<k) (hp : k<p) (he : p^2=g*k) :
    Eligible S t (2*p/S.width) p k g ↔ Rigid S t (p/k) := by
  have hp' := hk.trans hp
  have hg : 0<g := pos_of_mul_pos_left ((sq_pos_of_pos hp').trans_eq he) hk.le
  have hd := div_pos (mul_pos (show (0:ℝ)<2 by norm_num) hp') S.pos
  have hw : S.width*(2*p/S.width)=2*p := mul_div_cancel₀ _ S.pos.ne'
  constructor
  · intro h
    have hl := ((eligible_iff hv hd hk hp (add_pos hp' hg) he.le).mp h).2
    rcases hl with ⟨ht,ho⟩|⟨ht,ho⟩
    · obtain ⟨hh,h₀,hr,_⟩ := ordered_eq hk hp he ho
      exact ⟨hh,.inl ⟨ht,h₀,hr⟩⟩
    obtain ⟨hh,h₀,hr,_⟩ := ordered_eq hk hp he ho
    exact ⟨hh,.inr ⟨ht,h₀,hr⟩⟩
  rintro ⟨hh,hl⟩
  have ha := (area_control S hv hw hd).2.mpr hh
  have aux (l r : ℝ) (hl : 0<l) (hr : r/l=p/k) (heq : l+r=size S 0+size S 1) :
      2*p/S.width≤(p+g)*l ∧ 2*p/S.width≤(p+k)*r := by
    have h₁ := (div_eq_div_iff hl.ne' hk.ne').mp hr
    have h₂ := (div_eq_div_iff hl.ne' hp'.ne').mp (hr.trans (ratio hk hp he))
    rw [← heq] at ha
    constructor <;> linarith only [ha,h₁,h₂]
  refine ⟨hw,?_⟩
  rcases hl with ⟨ht,hl,hr⟩|⟨ht,hl,hr⟩
  · exact .inl ⟨ht,aux _ _ hl hr rfl⟩
  exact .inr ⟨ht,aux _ _ hl hr (add_comm _ _)⟩

end Planar.XY
