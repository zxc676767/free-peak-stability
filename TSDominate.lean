import TGBase
import TSMode
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open scoped Pointwise
def envelope (x : ℝ) := (1+|x|)*Real.exp (1-|x|/2)

theorem envelope_int : Integrable envelope := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=0) (p:=1) (b:=1/2)
    (by norm_num) le_rfl (by norm_num)
  have hj := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=1/2)
    (by norm_num) le_rfl (by norm_num)
  have he : IntegrableOn envelope (Ioi 0) := by
    apply ((hi.integrable.add hj.integrable).const_mul (Real.exp 1)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [envelope,Pi.add_apply,abs_of_pos (show 0 < t from ht),Real.rpow_one,Real.rpow_zero,
      Real.exp_sub,div_eq_mul_inv,← Real.exp_neg]
    ring_nf
  have hn : IntegrableOn envelope (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h := he.comp_neg
    have e : -(Ioi (0:ℝ)) = Iio 0 := by ext x;simp
    simpa only [e,envelope,abs_neg] using h
  exact integrableOn_univ.mp (by simpa using hn.union he)

end Planar.TS
