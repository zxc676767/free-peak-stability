import YHFee
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

/-- Joint integrability follows by taking products of the spatial data
with the two scalar weights before averaging over height. -/
theorem fee_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R μ) (hH : Integrable H μ) :
    Integrable (fun ω => fee n s (R ω) (H ω)) μ := by
  have hi := ((hR.mul_prod (signed_int hs (q n s))).sub (hH.mul_prod (w_int hs))).abs
  refine (hi.integral_prod_left.div_const (FG.J n s 0)).congr ?_
  filter_upwards with ω
  unfold fee
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change |R ω * signed n s (q n s) y-H ω*w n s y|=_
  rw [signed,←w_inv hn s hy,show R ω*(w n s y*(T s y)⁻¹-q n s*w n s y)-H ω*w n s y =
    w n s y*(((T s y)⁻¹-q n s)*R ω-H ω) by ring,abs_mul,abs_of_pos (w_pos n s hy)]

end Planar.YH
