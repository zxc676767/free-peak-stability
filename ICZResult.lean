import ICZFee
import ICZPrice
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


/-- Cumulative distribution of the product radius under the size bias.
The value at every threshold uses the same cutoff convention as the CDF. -/
theorem product_cdf (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hy : 0<y) :
    star n s (fun x => if invRad n (T s y) ≤ x then 1 else 0) =
    (massTo n s y + w n s y)/FG.J n s 0 := by
  have hp := scale_pos hn hs
  have ha : 0 < (1+s)*y := mul_pos hp hy
  have hm : Measurable (fun x => if invRad n (T s y) ≤ x then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  rw [star_law hn hs hm (a:=1) (b:=0) (fun _ _ => by split <;> simp),
    ← massTo_scale (by omega : 0<n) hp hy,scale_mass hn hs,mul_div_mul_left _ _ (by positivity)]
  congr 1
  have h : (∫ z in Ioi 0, (Iic ((1+s)*y)).indicator (w (n-1) (s/(1+s))) z) =
      massTo (n-1) (s/(1+s)) ((1+s)*y) := by
    rw [setIntegral_indicator measurableSet_Iic]
    rfl
  rw [←h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  simp only [←scale_inv n hp,mul_le_mul_iff_of_pos_left (factor_pos hn hs),
    inv_le_inv₀ (T_pos _ ha) (T_pos _ hz),(T_strict _).le_iff_le,Set.indicator,mem_Iic,
    mul_ite,mul_one,mul_zero]

end Planar.ICZ
