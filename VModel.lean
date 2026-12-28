import VBase
import BLRealize
import TPProjection

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


theorem high_zero (s : ℝ) : BP.high s 0 = T s := by ext y; simp [BP.high]

theorem flat_law (h : Law s f) (hn : 0<n) (hc : BL.ProfileOf f (BP.high s c)) :
    EqOn (lift f) (flat n s c) (Ioi 0) := by
  let _ := hn
  intro y hy
  rw [lift,CX.p,CX.tilt_info h,hc y hy,flat,mul_div_assoc]


theorem ref_eq (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    ref n s y = CX.p (Center.cube n) (Center.W n s) y := by
  rw [ref,flat,high_zero,p₀_formula hs hy]

theorem tv_law (h : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    tv (lift f) (ref n s) = TD.dist s f := by
  rw [TD.projection h hn hs,tv,one_div,div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [lift,ref_eq hs (show 0 < y from hy)]

theorem flat_dist (h : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : BL.ProfileOf f (BP.high s c)) : TD.dist s f = dist n s c := by
  rw [← tv_law h hn hs,dist,tv,tv]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [flat_law h hn hc hy]

end Planar.V
