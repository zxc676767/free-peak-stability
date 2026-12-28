import XWTime
import XWCap
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Ref BP LB XY
variable {s y t c x b a u v k g p : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob


theorem tangent (hs : 0<1+2*s) (hq : QData s U V) (hy : 0<y)
    (h : T s y=2/(1+2*s)) (ha : 1/2<1+2*s) :
    let a := 1+2*s
    U (-cZ s y) ≤ (1+cZ s y)/(2*a)+
      ((a+1/2)/(a+1)*((3*a-1)^2/(17*a^2+2*a+1)))*fZ s y := by
  let a := 1+2*s
  have hp : 0<a := hs
  have hu : 0<a-1/2 := sub_pos.mpr ha
  have he : s=(a-1)/2 := by unfold a;ring
  obtain ⟨t,ht,ht₀,ht₁,ht₂⟩ := times ha he h
  have hc := cZ_in hs hy
  have hm := (priceZ hs hq ht).2.2 (-cZ s y)
    ⟨(neg_lt_neg hc.2).le,by linarith only [hc.1]⟩
  have hb : 1/hZ s t-1= -(1/(2*a)) := by
    unfold hZ Z
    change 1/(a/2*T s t)-1=_
    rw [ht₀]
    field_simp
    ring
  rw [hb] at hm
  have hw : 0<1+s := by linarith
  have hw' : 0≤fZ s y := by unfold fZ;positivity
  refine hm.trans ?_
  refine le_trans (b:=(1+cZ s y)/(2*a)+(fZ s t-QZ s t/a)) ?_ ?_
  · apply le_of_eq
    unfold cZ
    ring
  rw [intercept ha he h ht₀ ht₂]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (decay_bound ha he ht₂ ht₁) (by positivity)) hw')

end Planar.XW
