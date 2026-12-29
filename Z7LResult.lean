import Z7LLift
import Z7PNoise
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000

open ND Dimension CX

/-- The bound is for the original, variance-standardized information, including a
possible atom at its minimum. No assumption on a transport or a CDF is required. -/
theorem linear {n : ℕ} (hn : 0 < n) {f : Space n → ℝ} (hf : Law 0 f)
    (hv : 0 < BL.variance f) :
    QC.kol f ≤ universal * (1/Real.sqrt n + (1-BL.variance f/n)) := by
  letI := hf.sampling_prob
  have hle : BL.variance f ≤ (n:ℝ) := (QS.raw hn hf (by norm_num : (0:ℝ) < 1) 0).1
  have hn' : 0 < (n:ℝ) := by positivity
  let s := Real.sqrt ((n:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  have hv' := Real.sqrt_pos.mpr hv
  have hr : 0 ≤ 3*(L/s)+((n:ℝ)-BL.variance f)/(n+1) :=
    add_nonneg (by have := Lpos; positivity)
      (div_nonneg (sub_nonneg.mpr hle) (by positivity))
  have h₀ : Real.sqrt (BL.variance f)/s ≤ 1 :=
    (div_le_one hs).mpr (Real.sqrt_le_sqrt (hle.trans (le_add_of_nonneg_right zero_le_one)))
  apply QC.kol_le hf
  intro t
  have hh := denoise (μ:=sampling f) (info_meas hf) (m:=BL.mean f) hs hr
    (lifted_linear hn hf) (t*Real.sqrt (BL.variance f))
  have ha := QS.scale (div_nonneg hv'.le hs.le) h₀ t
  rw [div_pow,Real.sq_sqrt hv.le,show s^2=(n:ℝ)+1 from Real.sq_sqrt (by positivity),
    div_mul_eq_mul_div,mul_comm _ t] at ha
  simp only [QC.cdf,QC.standardized,div_le_iff₀ hv']
  exact ((abs_sub_le _ _ _).trans (add_le_add hh ha)).trans (scale_num hn' hv.le hle)

theorem linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
      0 < BL.variance f → QC.kol f ≤ C*(1/Real.sqrt n+(1-BL.variance f/n)) :=
  ⟨universal,universal_pos,fun _ hn _ hf hv => linear hn hf hv⟩

end Planar.Z7
