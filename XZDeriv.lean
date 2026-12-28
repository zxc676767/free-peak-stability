import XZBase

noncomputable section
open Set Filter Real
open scoped Topology
namespace Planar.XZ
variable {x y r a : ℝ}

set_option maxHeartbeats 800000 in
theorem H_deriv (hx : 0<x) :
    HasDerivAt H (-((x^2-1)^2*R x)/(4*x^2*P x^2)) x := by
  have hp := P_pos hx
  have h := hasDerivAt_id' x
  have hn := (((h.pow 2).sub_const 1).mul (W_deriv x))
  have hd := ((h.const_mul 4).mul (P_deriv x))
  convert (Real.hasDerivAt_log hx.ne').sub (hn.div hd (by positivity)) using 1
  field_simp
  unfold R W P
  ring

set_option maxHeartbeats 800000 in
theorem G_deriv (hx : 1<x) :
    HasDerivAt G (8*x*H x/(x^2-1)^2) x := by
  have hx' := zero_lt_one.trans hx
  have hp := P_pos hx'
  have hb : 0<x^2-1 := by nlinarith only [hx]
  have h := hasDerivAt_id' x
  have h₁ := ((P_deriv x).div ((h.pow 4).const_mul 5) (by positivity)).log (by positivity)
  have h₂ := ((Real.hasDerivAt_log hx'.ne').const_mul 4).div
    ((h.pow 2).sub_const 1) hb.ne'
  convert h₁.sub h₂ using 1
  unfold H
  field_simp
  unfold P W
  ring

end Planar.XZ
