import Z9WD
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

variable {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]

def joint (A B : Measure ℝ) (m : ℝ) :=
  ENNReal.ofReal (m⁻¹) • A.prod B

instance (A B : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B] (m : ℝ) :
    IsFiniteMeasure (joint A B m) := by
  exact ⟨by rw [joint,Measure.smul_apply,smul_eq_mul]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

omit [IsFiniteMeasure A] [IsFiniteMeasure B] in
theorem joint_ae {f g : ℝ → Prop}
    (ha : ∀ᵐ x ∂A, f x) (hb : ∀ᵐ y ∂B, g y) :
    ∀ᵐ z ∂joint A B m, f z.1 ∧ g z.2 := by
  apply Measure.ae_smul_measure
  exact (Measure.quasiMeasurePreserving_fst.ae ha).and
    (Measure.quasiMeasurePreserving_snd.ae hb)

omit [IsFiniteMeasure A] in
theorem left_int (hi : Integrable X A) :
    Integrable (fun z => X z.1) (joint A B m) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  simpa using hi.mul_prod (integrable_const (μ:=B) (1:ℝ))

omit [IsFiniteMeasure B] in
theorem right_int (hi : Integrable X B) :
    Integrable (fun z => X z.2) (joint A B m) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  simpa using (integrable_const (μ:=A) (1:ℝ)).mul_prod hi

theorem left_eq (ha : A.real univ = m) (hb : B.real univ = m) (X : ℝ → ℝ) :
    (∫ z, X z.1 ∂joint A B m) = ∫ x, X x ∂A := by
  have hm : 0 ≤ m := ha ▸ measureReal_nonneg
  rw [joint,integral_smul_measure,integral_fun_fst,smul_eq_mul,smul_eq_mul,hb,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hm)]
  rcases hm.eq_or_lt with h|h
  · have h₁ : A = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← ENNReal.ofReal_toReal (measure_ne_top A univ)]
      rw [← Measure.real,ha,← h,ENNReal.ofReal_zero]
    simp [h₁,← h]
  exact inv_mul_cancel_left₀ h.ne' _

theorem right_eq (ha : A.real univ = m) (hb : B.real univ = m) (X : ℝ → ℝ) :
    (∫ z, X z.2 ∂joint A B m) = ∫ x, X x ∂B := by
  rw [joint,integral_smul_measure,integral_fun_snd,ha]
  exact (show _ = _ by
    have e := left_eq hb ha X
    rw [joint,integral_smul_measure,integral_fun_fst,ha] at e
    exact e)

theorem joint_mass (ha : A.real univ = m) (hb : B.real univ = m) :
    (joint A B m).real univ = m := by
  simpa only [integral_const,smul_eq_mul,mul_one,ha] using left_eq ha hb (fun _ => 1)

theorem bounded_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hm : Measurable Y) (hh : Measurable h)
    (hu : Bounded h) : Integrable (fun x => h (Y x)) μ := by
  obtain ⟨C,hc⟩ := hu
  exact (integrable_const C).mono' (hh.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc (Y x))

end Planar.Z9
