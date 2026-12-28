import KNPair
import KNGood

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

def scale (K : Set JW.E) := (volume.real K / V₀) ^ (1 / (3:ℝ))

theorem scale_pos (hK : PR.Solid K) : 0<scale K :=
  Real.rpow_pos_of_pos (div_pos hK.pos Vpos) _

theorem root_error (hK : PR.Solid K) (ht : 1≤t) (hr : 0<r)
    (he : delta (JW.slice 0 t) (shell K z r) ≤ d) :
    |t-scale K*r| ≤ d/V₀ := by
  have hp := scale_pos hK
  have hs : scale K ^ 3 = volume.real K / V₀ :=
    CX.rroot (div_pos hK.pos Vpos).le (by decide : 0<3)
  have hv := (volume_delta (body_compact 0 t) (shell_compact hK z r)).trans he
  rw [body_vol (zero_lt_one.trans_le ht),shell_vol K z hr.le] at hv
  apply (cube ht (mul_pos hp hr).le).trans
  rw [le_div_iff₀ Vpos,← abs_of_pos Vpos,← abs_mul,mul_pow,hs]
  have hz := Vpos
  rw [show (t^3-volume.real K/V₀*r^3)*V₀=V₀*t^3-r^3*volume.real K by field_simp;ring]
  exact hv

theorem Two.solve_fit (h : Two C c g K z u v)
    (hs : budget C*c≤V₀/32) (hK : PR.Solid K) :
    |shift c g| ≤ 10*(budget C*c/V₀) ∧ 1/2≤scale K ∧ scale K≤2 ∧
      1/8 ≤ 1-(shift c g+u)/(shift c g+v) := by
  have hp : 0<shift c g+v := by linarith only [h.pos,h.lo.2,h.hi.1]
  have hh : budget C*c/V₀ ≤ 1/32 := (div_le_iff₀ Vpos).mpr (by linarith)
  exact solve h.lo h.hi (root_error hK h.lo.1.le h.pos h.first)
    (root_error hK (by linarith only [h.hi.1]) hp h.second) hh

end Planar.KN
