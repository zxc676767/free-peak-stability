import JWProb

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
theorem cdf_swap (n : ℕ) (x : ℝ) :
    (∫ r, R n r * cdf n (x/r) ∂unit) = weighted n x := by
  let g := fun t r : ℝ => if r*t ≤ x then pdf n t * R n r else 0
  have hg : Integrable (Function.uncurry g) (pos.prod unit) := by
    have hi : Integrable (pdf n) pos := pdf_int n
    exact (hi.mul_prod (R_int n)).indicator
      (measurableSet_le (measurable_snd.mul measurable_fst) measurable_const)
  trans ∫ r, ∫ t, g t r ∂pos ∂unit
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
    have he : (fun t => g t r) = (Iic (x/r)).indicator (fun t => pdf n t * R n r) := by
      ext t
      simp [g,indicator,le_div_iff₀ hr.1,mul_comm r t]
    rw [he,pos,setIntegral_indicator measurableSet_Iic,
      show Ioi (0:ℝ) ∩ Iic (x/r) = Ioc 0 (x/r) from rfl,integral_mul_const,mul_comm,cdf]
  letI : SFinite unit := by unfold unit; infer_instance
  letI : SFinite pos := by unfold pos; infer_instance
  rw [← integral_integral_swap hg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  simp [g,R,ite_mul,mul_ite]
end Planar.JW
