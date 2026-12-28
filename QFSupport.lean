import QFCdf
import HRLowLaw
import BLRealize

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.QF
open BP HD
variable {n : ℕ} {a b β M : ℝ}


open ND Dimension BL QC
variable {f : Space n → ℝ}

theorem supported (hf : Law 0 f) (hn : 0 < n) (ha : 0 < a) (hp : ProfileOf f (BP.low 0 a)) :
    ∀ᵐ x ∂sampling f, information f x ≤ a := by
  have he : (sampling f).map (information f) (Iic a)ᶜ = 0 := by
    rw [HR.low_distribution hf hn ha hp,HR.given,Measure.smul_apply,
      Measure.restrict_apply measurableSet_Iic.compl]
    rw [compl_inter_self,measure_empty]
    simp
  rw [Measure.map_apply (CX.info_meas hf) measurableSet_Iic.compl] at he
  exact ae_iff.mpr he

theorem cdf_one (hf : Law 0 f) (he : ∀ᵐ x ∂sampling f, standardized f x ≤ b) :
    cdf f b = 1 := by
  letI := hf.sampling_prob
  have h : {x | standardized f x ≤ b} =ᵐ[sampling f] univ := by
    filter_upwards [he] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => hx⟩
  rw [cdf,Measure.real,measure_congr h,measure_univ,ENNReal.toReal_one]

theorem standardize_upper (hn : 0 < n) (hβ : 0 < β)
    (hv : variance f = β*n)
    (he : ∀ᵐ x ∂sampling f, information f x ≤ a)
    (hu : a - mean f ≤ b * Real.sqrt (n:ℝ)) :
    ∀ᵐ x ∂sampling f, standardized f x ≤ b / Real.sqrt β := by
  have hn' : (0:ℝ) < n := by positivity
  filter_upwards [he] with x hx
  rw [standardized,hv,Real.sqrt_mul hβ.le,div_le_iff₀ (by positivity),← mul_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hβ).ne']
  linarith only [hx,hu]

end Planar.QF
