import Z7LCross
import JAGamma
import BLTail

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open CX

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Ω → ℝ}

theorem tail_integral (hu : Measurable U) (a : ℝ) :
    (∫ x, BL.tail a (U x) ∂μ) = 1 - μ.real {x | U x ≤ a} := by
  have he : (fun x => BL.tail a (U x)) = {x | U x ≤ a}ᶜ.indicator (1 : Ω → ℝ) := by
    ext x
    simp [BL.tail,indicator,not_le]
  have hs := measurableSet_le hu (measurable_const (a:=a))
  rw [he,integral_indicator_one hs.compl,measureReal_compl hs,measureReal_univ_eq_one]

theorem survival_integral (hu : Measurable U) (a : ℝ) :
    (∫ x, min 1 (Real.exp (U x-a)) ∂μ) = 1-cdf (lifted μ U) a := by
  letI := lp (μ:=μ) hu
  have he := tail_integral (μ:=μ.prod noise) (zm hu) a
  rw [integral_prod _ (BL.tail_int (zm hu) a)] at he
  simp only [Z,BL.noise_tail] at he
  rw [cdf_eq_real,lifted,map_measureReal_apply (zm hu) measurableSet_Iic]
  exact he

theorem survival_integrable (hu : Measurable U) (a : ℝ) :
    Integrable (fun x => min 1 (Real.exp (U x-a))) μ := by
  apply (integrable_const (1:ℝ)).mono'
    (measurable_const.min ((hu.sub measurable_const).exp)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (Real.exp_pos _).le)]
  exact min_le_left _ _

theorem memoryless_interval (hu : Measurable U) (a : ℝ) :
    cdf (lifted μ U) a ≤ μ.real {x | U x ≤ a} ∧
    μ.real {x | U x ≤ a} ≤ 2*cdf (lifted μ U) (a+1)-cdf (lifted μ U) a := by
  have i := BL.tail_int (μ:=μ) hu a
  have j := survival_integrable (μ:=μ) hu a
  have l := survival_integrable (μ:=μ) hu (a+1)
  have h₁ := integral_mono i j (by
    intro x
    dsimp only [BL.tail]
    split_ifs with h
    · exact le_min le_rfl (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h.le))
    exact le_min zero_le_one (Real.exp_pos _).le)
  have h₂ := integral_mono (l.const_mul 2) (i.add j) (by
    intro x
    change 2*min 1 (Real.exp (U x - (a+1))) ≤ BL.tail a (U x) + min 1 (Real.exp (U x-a))
    unfold BL.tail
    split_ifs with h
    · rw [min_eq_left (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h.le))]
      linarith only [min_le_left (1:ℝ) (Real.exp (U x - (a+1)))]
    rw [zero_add, min_eq_right (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_of_not_gt h)))]
    have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    calc
      _ ≤ 2 * Real.exp (U x-(a+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ Real.exp 1 * Real.exp (U x-(a+1)) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1;ring)
  rw [tail_integral hu,survival_integral hu] at h₁
  erw [integral_const_mul,integral_add i j,tail_integral hu,survival_integral hu,
    survival_integral hu] at h₂
  constructor <;> linarith only [h₁,h₂]

/-- Transfer a uniform CDF estimate from the independent exponential lift
back to the original variable, allowing atoms in its distribution. -/
theorem denoise (hu : Measurable U) {s m r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (h : ∀ t : ℝ, |cdf (lifted μ U) (t+(m+1)) - QC.Phi (t/s)| ≤ r) (t : ℝ) :
    |μ.real {x | U x - m ≤ t} - QC.Phi (t/s)| ≤ 10*(r+1/s/TG.K) := by
  have hh := memoryless_interval (μ:=μ) hu (t+m)
  have h₁ := (abs_le.mp (h (t-1))).1
  have h₂ := (abs_le.mp (h t)).2
  rw [show t-1+(m+1)=t+m by ring] at h₁
  rw [←add_assoc] at h₂
  have h₃ := QE.phi_abs (t/s) ((t-1)/s)
  rw [←sub_div, sub_sub_cancel, abs_of_pos (by positivity : 0 < 1/s)] at h₃
  have h₄ := (abs_le.mp h₃).2
  have h₅ : 0 ≤ 1/s/TG.K := div_nonneg (by positivity) TG.K_pos.le
  have h₆ := add_nonneg hr h₅
  simp only [sub_le_iff_le_add]
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,h₁,h₂,h₄,h₅,h₆]

end Planar.Z7
