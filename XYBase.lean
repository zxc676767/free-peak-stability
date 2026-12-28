import OKStrictAspect

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

/-- Ordinary and size-biased upper tails. -/
def RZ (s y : ℝ) := Real.exp (-y)*(1+T s y)
def QZ (s y : ℝ) := Real.exp (-y)*(1+T s y+(1+s)*(T s y)^2/2)
def RW (s y : ℝ) := Real.exp (-y)*(1-s*T s y)
def QW (s y : ℝ) := Real.exp (-y)*(1-s*T s y)*(1+(1+s)*T s y)

def cZ (s y : ℝ) := 1-2*QZ s y
def cW (s y : ℝ) := 1-2*QW s y
def fZ (s y : ℝ) := (1+s)*Real.exp (-y)*(T s y)^2
def fW (s y : ℝ) := 2*(1+s)*Real.exp (-y)*(1-s*T s y)*T s y
def hZ (s y : ℝ) := Z s y
def hW (s y : ℝ) := (1+2*s)*T s y

theorem decay (s y : ℝ) : 1-s*T s y = Real.exp (-s*y) := by
  by_cases h : s=0
  · simp [h]
  rw [T,if_neg h,mul_div_cancel₀ _ h,sub_sub_cancel]

theorem QZ_deriv (s y : ℝ) :
    HasDerivAt (QZ s) (-Real.exp (-y)*(1+s)*(1+2*s)*(T s y)^2/2) y := by
  have hd := T_deriv s y
  convert ((hasDerivAt_id' y).neg.exp).mul
    ((hd.const_add 1).add ((((hd.pow 2).const_mul (1+s)).div_const 2))) using 1
  rw [← decay]
  ring

theorem QZ_lt (hs : 0<1+2*s) (hy : 0<y) : QZ s y<1 := by
  have hh : StrictAntiOn (QZ s) (Ici 0) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg
      (f':=fun t => -Real.exp (-t)*(1+s)*(1+2*s)*(T s t)^2/2) (convex_Ici _)
      (fun t _ => (QZ_deriv s t).continuousAt.continuousWithinAt)
      (fun t _ => (QZ_deriv s t).hasDerivWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have hu := T_pos s (show 0<t from ht)
    have hp : 0<1+s := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) hp) hs)
      (sq_pos_of_pos hu)) (by norm_num)
  simpa [QZ,T_zero] using hh (left_mem_Ici) (mem_Ici.mpr hy.le) hy

theorem QW_eq (s y : ℝ) :
    QW s y=QZ s y-Real.exp (-y)*((1+s)*(1+2*s)/2*(T s y)^2) := by
  unfold QW QZ
  ring

theorem cZ_in (hs : 0<1+2*s) (hy : 0<y) : cZ s y ∈ Ioo (-1:ℝ) 1 := by
  have ht := T_pos s hy
  have hp : 0<1+s := by linarith
  have hh : 0<QZ s y := by unfold QZ;positivity
  unfold cZ
  constructor <;> linarith only [hh,QZ_lt hs hy]

theorem cW_in (hs : 0<1+2*s) (hy : 0<y) : cW s y ∈ Ioo (-1:ℝ) 1 := by
  have ht := T_pos s hy
  have hp : 0<1+s := by linarith
  have hh : 0<QW s y := by unfold QW;rw [decay];positivity
  have hl : QW s y < QZ s y := by rw [QW_eq];exact sub_lt_self _ (by positivity)
  unfold cW
  constructor <;> linarith only [hh,hl,QZ_lt hs hy]

end Planar.XY
