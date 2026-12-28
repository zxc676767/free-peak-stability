import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PM
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}
  {q γ : Ω → ℝ} {N : Ω → Γ} {V : Γ → ℝ} {C R : ℝ} {A B : Set Γ}

structure Weight (μ : Measure Ω) (q : Ω → ℝ) : Prop where
  int : Integrable q μ
  pos : ∀ᵐ x ∂μ, 0<q x

def weighted (μ : Measure Ω) (q : Ω → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (q x))

theorem Weight.finite (h : Weight μ q) : IsFiniteMeasure (weighted μ q) :=
  isFiniteMeasure_withDensity_ofReal h.int.hasFiniteIntegral

theorem Weight.ae_iff (h : Weight μ q) {P : Ω → Prop} :
    (∀ᵐ x ∂weighted μ q, P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [weighted,ae_withDensity_iff' h.int.aemeasurable.ennreal_ofReal]
  constructor
  · intro hp
    filter_upwards [hp,h.pos] with x hx hq
    exact hx (ENNReal.ofReal_pos.mpr hq).ne'
  exact fun hp => hp.mono fun _ hx _ => hx

theorem Weight.integrable (h : Weight μ q) {f : Ω → ℝ} :
    Integrable f (weighted μ q) ↔ Integrable (fun x => q x * f x) μ := by
  rw [weighted,integrable_withDensity_iff_integrable_smul₀' h.int.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [h.pos] with x hx
  simp only [ENNReal.toReal_ofReal hx.le,smul_eq_mul]

theorem Weight.integral (h : Weight μ q) (f : Ω → ℝ) :
    (∫ x, f x ∂weighted μ q) = ∫ x, q x * f x ∂μ := by
  rw [weighted,integral_withDensity_eq_integral_toReal_smul₀ h.int.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.pos] with x hx
  simp only [ENNReal.toReal_ofReal hx.le,smul_eq_mul]

theorem Weight.set_integral [SFinite μ] (h : Weight μ q) (S : Set Ω) (f : Ω → ℝ) :
    (∫ x in S, f x ∂weighted μ q) = ∫ x in S, q x * f x ∂μ := by
  rw [weighted,setIntegral_withDensity_eq_setIntegral_toReal_smul₀' S
    h.int.aemeasurable.ennreal_ofReal.restrict (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h.pos] with x hx
  simp only [ENNReal.toReal_ofReal hx.le,smul_eq_mul]

def part (hN : AEMeasurable N μ) := MeasurableSpace.comap (hN.mk N) inferInstance

def mean (q : Ω → ℝ) (hN : AEMeasurable N μ) (γ : Ω → ℝ) : Ω → ℝ :=
  (weighted μ q)[γ | part hN]

theorem part_le (hN : AEMeasurable N μ) : part hN ≤ ‹MeasurableSpace Ω› :=
  hN.measurable_mk.comap_le

theorem mean_meas (q : Ω → ℝ) (hN : AEMeasurable N μ) (γ : Ω → ℝ) :
    Measurable (mean q hN γ) :=
  ((stronglyMeasurable_condExp (μ:=weighted μ q) (m:=part hN) (f:=γ)).mono (part_le hN)).measurable

theorem mean_factor (q : Ω → ℝ) (hN : AEMeasurable N μ) (γ : Ω → ℝ) :
    ∃ f : Γ → ℝ, Measurable f ∧ mean q hN γ =ᵐ[μ] f ∘ N := by
  have hm : StronglyMeasurable[MeasurableSpace.comap (hN.mk N) inferInstance]
      (mean q hN γ) := stronglyMeasurable_condExp
  obtain ⟨f,hf,he⟩ := hm.exists_eq_measurable_comp
  refine ⟨f,hf.measurable,?_⟩
  rw [he]
  filter_upwards [hN.ae_eq_mk] with x hx
  simp only [Function.comp_apply,hx]

end Planar.PM
