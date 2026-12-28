import JGBase
import JHLaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

/-- Multiplication by a power shifts the integer-shape gamma law. -/
theorem shift (hk : 0 < k) (j : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, (S k x)^j * g (S k x) ∂raw k) =
      ((k+j-1).factorial:ℝ) / ((k-1).factorial:ℝ) *
        ∫ x, g (S (k+j) x) ∂raw (k+j) := by
  have h1 : Measurable (fun x : ℝ => x^j * g x) := (measurable_id.pow_const _).mul hg
  have E := integral_map (S_meas k).aemeasurable h1.aestronglyMeasurable
    (μ:=raw k)
  have E' := integral_map (S_meas (k+j)).aemeasurable hg.aestronglyMeasurable
    (μ:=raw (k+j))
  rw [S_gammaSucc hk,HR.gammaSucc,HR.kernelLaw,integral_withDensity_eq_integral_toReal_smul
    (((HD.w_cont _).measurable.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at E
  rw [S_gammaSucc (by omega),HR.gammaSucc,HR.kernelLaw,integral_withDensity_eq_integral_toReal_smul
    (((HD.w_cont _).measurable.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at E'
  rw [← E,← E',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h : 0 < x := hx
  simp only [HD.w,ENNReal.toReal_ofReal (by positivity :
    0 ≤ Real.exp (-x) * x^(k-1) / ((k-1).factorial:ℝ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-x) * x^(k+j-1) / ((k+j-1).factorial:ℝ)),
    smul_eq_mul]
  rw [show k+j-1=k-1+j by omega,pow_add]
  field_simp
  ring

end Planar.JG
