import XZGlobal

noncomputable section
open Set Filter Real
open scoped Topology
namespace Planar.XZ
variable {x y r a : ℝ}

open Ref
variable {s : ℝ}

theorem exp_bound (hs : 0<1+2*s) (hy : T s y = 2/(1+2*s)) :
    exp y ≤ P (√(1+2*s))/(5*(√(1+2*s))^4) := by
  by_cases h : s=0
  · subst s
    simp [T] at hy
    rw [hy]
    convert exp_two.le using 1
    norm_num [P]
  let u := √(1+2*s)
  have hu : 0<u := sqrt_pos.mpr hs
  have hh : u^2=1+2*s := sq_sqrt hs.le
  have he : u≠1 := by
    intro hv
    rw [hv] at hh
    exact h (by linarith only [hh])
  have hdec : exp (-s*y)=(u^2)⁻¹ := by
    rw [←XY.decay,hy,hh]
    field_simp
    ring
  have hl := congrArg log hdec
  rw [log_exp,log_inv,log_pow] at hl
  push_cast at hl
  have hy' : y=4*log u/(u^2-1) := by
    rw [hh,add_sub_cancel_left,eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ)≠0) h)]
    linarith only [hl]
  rw [hy']
  exact log_bound hu he

theorem formula (hs : 0<1+2*s) (hy : T s y = 2/(1+2*s)) :
    P (√(1+2*s))/(5*(√(1+2*s))^4) =
      1+T s y+(1+s)*(T s y)^2/2+3/5*(1+s)*(T s y)^2*√(1+2*s) := by
  let u := √(1+2*s)
  have hu : 0<u := sqrt_pos.mpr hs
  have hh : u^2=1+2*s := sq_sqrt hs.le
  rw [show T s y=2/u^2 from hy.trans (by rw [hh]),show 1+s=(u^2+1)/2 by linarith only [hh]]
  change P u/(5*u^4)=1+2/u^2+(u^2+1)/2*(2/u^2)^2/2+3/5*((u^2+1)/2)*(2/u^2)^2*u
  unfold P
  field_simp
  ring

/-- A uniform estimate at the unconstrained maximum of the Z curve. -/
theorem bound (hs : 0<1+2*s) (hy : T s y = 2/(1+2*s)) :
    1+XY.cZ s y ≤ 6/5*XY.fZ s y*√(1+2*s) := by
  have h := (exp_bound hs hy).trans_eq (formula hs hy)
  have he := mul_le_mul_of_nonneg_left h (exp_pos (-y)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at he
  unfold XY.cZ XY.QZ XY.fZ
  linarith only [he]

end Planar.XZ
