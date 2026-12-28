import XWTangent
import XWActive
import XZResult
import XYAlgebra
import OBPoint
import XSResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Ref BP LB XY
variable {s y t c x b a u v k g p : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob


/-- Both prices bind at every admissible parameter. -/
theorem crossing (hs : 0<1+2*s) (hq : QData s U V) (hp : LX.Peak U V c) :
    U c^2=U (-c)*V (-c) := by
  obtain ⟨y,hy,hz,_⟩ := Median.cutoff hs
  have ht : T s y=2/(1+2*s) := by
    unfold Z at hz
    rw [eq_div_iff hs.ne']
    linarith only [hz]
  obtain ⟨hx,he,hb⟩ := priceZ hs hq hy
  have hu := hb c (Ioo_subset_Icc_self hp.1)
  rw [hZ,hz,div_one,sub_self,zero_mul,add_zero,← he] at hu
  refine active hs hq hp hx hu ?_
  obtain ⟨hk,hg,h₁,h₂,h₃,h₄⟩ := upper hs hq hx
  have hf : 0<fZ s y := mul_pos (mul_pos (by linarith only [hs])
    (Real.exp_pos _)) (sq_pos_of_pos (T_pos s hy))
  rw [he]
  exact XY.algebra hs hk hg hf h₁ h₂ h₃ h₄ (XZ.bound hs ht) (tangent hs hq hy ht)

theorem singleton (hs : 0<1+2*s) (hq : QData s U V) (hp : LX.Peak U V c) :
    Icc (U c/U (-c)) (V (-c)/U c) = {U c/U (-c)} := by
  have hh : 0<U c := hp.2.1.trans_eq (OK.at_peak hs (OK.left hs) hq hp).2.1
  have hk := (upper hs hq hp.1).1
  have he : V (-c)/U c=U c/U (-c) := (div_eq_div_iff hh.ne' hk.ne').mpr
    (by linarith only [crossing hs hq hp])
  rw [he,Icc_self]

end Planar.XW
