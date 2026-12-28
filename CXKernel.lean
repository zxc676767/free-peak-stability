import CenterDensity

/-! The density of a random variable after adding a rate-one exponential. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {φ : ℝ → ℝ}

def tilt (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) :=
  ∫ x in {x | X x ≤ t}, Real.exp (X x) ∂μ
def p (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) := Real.exp (-t) * tilt μ X t
def k (a t : ℝ) := if a ≤ t then Real.exp (a-t) else 0

theorem k_mem (a t : ℝ) : 0 ≤ k a t ∧ k a t ≤ 1 := by
  unfold k
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem k_meas {β : Type*} [MeasurableSpace β] {A B : β → ℝ}
    (ha : Measurable A) (hb : Measurable B) : Measurable fun z => k (A z) (B z) :=
  Measurable.ite (measurableSet_le ha hb) (ha.sub hb).exp measurable_const

theorem k_int (hx : Measurable X) (t : ℝ) :
    Integrable (fun x => k (X x) t) μ :=
  (integrable_const (1:ℝ)).mono' (k_meas hx measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (k_mem _ _).1]; exact (k_mem _ _).2)

omit [IsProbabilityMeasure μ] in
theorem p_eq (hx : Measurable X) (t : ℝ) :
    p μ X t = ∫ x, k (X x) t ∂μ := by
  rw [p,tilt,← integral_indicator (measurableSet_le hx measurable_const),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [indicator,mem_setOf_eq,k]
  split
  · rw [← Real.exp_add]; congr 1; ring
  · rw [mul_zero]

theorem p_nonneg (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : 0 ≤ p μ X t :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem p_bound (hx : Measurable X) (t : ℝ) : p μ X t ≤ 1 := by
  rw [p_eq hx]
  simpa using integral_mono (k_int (μ:=μ) hx t) (integrable_const (1:ℝ))
    (fun x => (k_mem (X x) t).2)

theorem p_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) :
    Measurable (p μ X) := by
  rw [funext (p_eq hx)]
  exact (show Measurable (fun z : Ω × ℝ => k (X z.1) z.2) from
    k_meas (hx.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_left'.measurable

omit [IsProbabilityMeasure μ] in
theorem p_zero (h : ∀ᵐ x ∂μ, 0 ≤ X x) {t : ℝ} (ht : t < 0) :
    p μ X t = 0 := by
  have he : μ {x | X x ≤ t} = 0 :=
    measure_mono_null (fun _ hx => not_le_of_gt ((show _ ≤ t from hx).trans_lt ht)) (ae_iff.mp h)
  simp [p,tilt,he]

theorem tilt_shift (μ : Measure Ω) (X : Ω → ℝ) (d t : ℝ) :
    tilt μ (fun x => X x + d) t = Real.exp d * tilt μ X (t-d) := by
  simp_rw [tilt, ← le_sub_iff_add_le, add_comm (X _) d, Real.exp_add,integral_const_mul]

end Planar.CX
