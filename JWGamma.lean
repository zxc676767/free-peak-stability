import HWExample
import HBLaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
open Real

def pdf (n : ℕ) (t : ℝ) := t^n * exp (-t) / (n.factorial:ℝ)
def cdf (n : ℕ) (q : ℝ) := ∫ t in Ioc 0 q, pdf n t

theorem cdf2 (hx : 0 ≤ x) : cdf 2 x = 1-tail2 x/2 := by
  have hd (t : ℝ) : HasDerivAt (fun y => -(tail2 y)/2) (pdf 2 t) t := by
    convert (dtail2 t).neg.div_const 2 using 1
    norm_num [pdf,Nat.factorial]
  rw [cdf,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (pdf 2) by unfold pdf;fun_prop).intervalIntegrable _ _)]
  norm_num [tail2]
  ring

theorem cdf3 (hx : 0 ≤ x) : cdf 3 x = 1-tail3 x/6 := by
  have hd (t : ℝ) : HasDerivAt (fun y => -(tail3 y)/6) (pdf 3 t) t := by
    convert (dtail3 t).neg.div_const 6 using 1
    norm_num [pdf,Nat.factorial]
  rw [cdf,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (pdf 3) by unfold pdf;fun_prop).intervalIntegrable _ _)]
  norm_num [tail3]
  ring

theorem cdf1 (hx : 0 ≤ x) : cdf 1 x = 1-(1+x)*exp (-x) := by
  have hd (t : ℝ) : HasDerivAt (fun y => -((1+y)*exp (-y))) (pdf 1 t) t := by
    convert (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_id' t).neg.exp).neg using 1
    norm_num [pdf]
    ring
  rw [cdf,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (pdf 1) by unfold pdf;fun_prop).intervalIntegrable _ _)]
  norm_num
  ring

theorem quantile3 (hx : 0 < x) (ht : tail3 x = 3*(1-c)) :
    cdf 3 x = (1+c)/2 ∧ 2*cdf 2 x-1-c = mass3 x := by
  rw [cdf2 hx.le,cdf3 hx.le,ht]
  unfold tail3 at ht
  unfold tail2 mass3
  constructor <;> linarith only [ht]

theorem quantile2 (hx : 0 < x) (ht : tail2 x = 1-c) :
    cdf 2 x = (1+c)/2 ∧ 2*cdf 1 x-1-c = mass2 x := by
  rw [cdf1 hx.le,cdf2 hx.le,ht]
  unfold tail2 at ht
  unfold mass2
  constructor <;> linarith only [ht]
end Planar.JW
