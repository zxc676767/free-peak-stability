import Z8LFTC
import Z8ARank
noncomputable section
open MeasureTheory Filter Set
namespace Planar.Z8L
open QC Z8E
set_option maxHeartbeats 900000

variable {x y t r k d m a b w : ℝ} {n : ℕ}


open ND Dimension
variable {f : Space n → ℝ} {Ω : Type*} [MeasurableSpace Ω]

def test (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) :=
  ∫ z, Z8E.slope t (X z)-X z*kernel t (X z) ∂P

theorem test_cdf {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hx : Measurable X) (t : ℝ) :
    test P X t = P.real {z | X z ≤ t} - Phi t := by
  have hm : MeasurableSet {z | X z ≤ t} := measurableSet_le hx measurable_const
  have he : (fun z => Z8E.slope t (X z)-X z*kernel t (X z)) =
      fun z => {z | X z ≤ t}.indicator (1 : Ω → ℝ) z-Phi t := by
    ext z
    simp only [slope_equation,indicator,mem_setOf_eq,Pi.one_apply]
  have hi : Integrable (1 : Ω → ℝ) P := integrable_const (1:ℝ)
  rw [test,he,integral_sub (hi.indicator hm) (integrable_const _),
    integral_indicator_one hm,integral_const,measureReal_univ_eq_one,one_smul]

def scaled (f : Space n → ℝ) (b : ℝ) (z : Space n) := QC.standardized f z*Real.sqrt b

theorem test_scaled (hf : Law 0 f) (hb : 0 < b) (t : ℝ) :
    QC.cdf f t-QC.Phi t = test (sampling f) (scaled f b) (t*Real.sqrt b)
      +Phi (t*Real.sqrt b)-Phi (t*Real.sqrt b/Real.sqrt b) := by
  letI := hf.sampling_prob
  have hp := Real.sqrt_pos.mpr hb
  have hm : Measurable (scaled f b) := (Z8A.std_meas hf).mul_const _
  rw [test_cdf hm,sub_add_cancel,mul_div_cancel_right₀ _ hp.ne']
  simp only [scaled,mul_le_mul_iff_of_pos_right hp,QC.cdf]

theorem test_reversed (hf : Law 0 f) (hb : 0 < b) (t : ℝ) :
    QC.Phi t-QC.cdf f t ≤ test (sampling f) (fun z => -scaled f b z) (-t*Real.sqrt b)
      +Phi (-t*Real.sqrt b)-Phi (-t*Real.sqrt b/Real.sqrt b) := by
  letI := hf.sampling_prob
  have hp := Real.sqrt_pos.mpr hb
  have hm : Measurable (scaled f b) := (Z8A.std_meas hf).mul_const _
  rw [test_cdf hm.neg,sub_add_cancel,mul_div_cancel_right₀ _ hp.ne',Phi_minus]
  have hs : {z | QC.standardized f z ≤ t}ᶜ ⊆ {z | -scaled f b z ≤ -t*Real.sqrt b} := by
    intro z hz
    change ¬ QC.standardized f z ≤ t at hz
    change -(QC.standardized f z * Real.sqrt b) ≤ -t*Real.sqrt b
    rw [neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (lt_of_not_ge hz).le hp.le
  have he := measureReal_mono (μ:=sampling f) hs
  rw [measureReal_compl (measurableSet_le (Z8A.std_meas hf) measurable_const),
    measureReal_univ_eq_one] at he
  rw [QC.cdf]
  linarith only [he]

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {Q : Measure ℝ}
def gapInterval (F : ℝ → ℝ) (z : ℝ × ℝ) := ∫ s in Ioc (-z.2) (-z.1), F s
def gain (t : ℝ) (z : ℝ × ℝ) := Z8E.slope t (-z.2)-Z8E.slope t (-z.1)

/-- The primitive of the signed correction has law Q. The coupling ν
is for the reflected sign, hence the original gap is (-z.2,-z.1]. -/
def Primitive (Q : Measure ℝ) (ν : Measure (ℝ × ℝ)) (m : ℝ) : Prop :=
  ∀ F : ℝ → ℝ, Integrable F Q →
    Integrable (gapInterval F) ν ∧ (∫ u, F u ∂Q) = m * (∫ z, gapInterval F z ∂ν)

theorem gain_bound [IsProbabilityMeasure Q] (hp : Primitive Q ν m)
    (ho : ∀ᵐ z ∂ν, z.1 ≤ z.2) (hm : 0 ≤ m) (t : ℝ) :
    m*(∫ z, gain t z ∂ν) ≤ m-(∫ s, regular t s ∂Q) := by
  obtain ⟨hi,he⟩ := hp _ (reg_int Q t)
  have hs : MeasurableSet {z : ℝ × ℝ | -z.2 ≤ t ∧ t < -z.1} :=
    (measurableSet_le measurable_snd.neg measurable_const).inter
      (measurableSet_lt measurable_const measurable_fst.neg)
  let A := {z : ℝ × ℝ | -z.2 ≤ t ∧ t < -z.1}
  have h : gain t =ᵐ[ν] fun z => A.indicator (1 : ℝ × ℝ → ℝ) z-gapInterval (regular t) z := by
    filter_upwards [ho] with z hz
    apply eq_sub_iff_add_eq.mpr
    simpa only [A,indicator,mem_setOf_eq,Pi.one_apply,gain,gapInterval] using jump_integral t (neg_le_neg hz)
  have hii : Integrable (1 : ℝ × ℝ → ℝ) ν := integrable_const (1:ℝ)
  rw [he,integral_congr_ae h,integral_sub (hii.indicator hs) hi,
    integral_indicator_one hs]
  linarith only [mul_le_mul_of_nonneg_left (show ν.real A ≤ 1 from measureReal_le_one) hm]

end Planar.Z8L