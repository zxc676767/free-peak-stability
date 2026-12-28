import OKStrictAspect

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {D E : Set Ω} {H : ℝ → Set Ω} {R Q P : ℝ}

theorem quantile_mono (hX : Integrable X μ) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (h : OK.Split μ X E v) (hv : 0<v)
    (he : (∫ ω in D, X ω ∂μ) = ∫ ω in E, X ω ∂μ) :
    μ.real D ≤ μ.real E := by
  let f := fun ω => v-X ω
  have hi : Integrable f μ := (integrable_const v).sub hX
  have hh : (∫ ω in D, f ω ∂μ) ≤ ∫ ω in E, f ω ∂μ := by
    rw [← integral_indicator hD,← integral_indicator hE]
    apply integral_mono_ae (hi.indicator hD) (hi.indicator hE)
    filter_upwards [h] with ω hω
    by_cases hD' : ω∈D <;> by_cases hE' : ω∈E
    · simp [hD',hE']
    · simpa only [indicator_of_mem hD',indicator_of_not_mem hE',f] using
        sub_nonpos.mpr (hω.2 hE').le
    · simpa only [indicator_of_not_mem hD',indicator_of_mem hE',f] using
        sub_nonneg.mpr (hω.1 hE').le
    simp [hD',hE']
  unfold f at hh
  rw [integral_sub (integrable_const _) hX.integrableOn,
    integral_sub (integrable_const _) hX.integrableOn,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,he,sub_le_sub_iff_right] at hh
  exact le_of_mul_le_mul_right hh hv

theorem quantile_price (h : FG.QuantileData μ X H U)
    (hX : Measurable X) (ha : ∀ᵐ ω ∂μ, X ω≠v) (hv : 0<v)
    (hm : (∫ ω, X ω ∂μ) = 1)
    (hR : (∫ _ in {ω | v<X ω}, (1:ℝ) ∂μ) = R)
    (hQ : (∫ ω in {ω | v<X ω}, X ω ∂μ) = Q)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hc' : c=1-2*Q) (hP : P=2*(Q-R)) :
    U c=P ∧ ∀ t∈Icc (-1:ℝ) 1, U t ≤ P+(1/v-1)*(t-c) := by
  let C := {ω | v<X ω}
  have hs : MeasurableSet C := measurableSet_lt measurable_const hX
  have hh : OK.Split μ X Cᶜ v := by
    filter_upwards [ha] with ω hx
    exact ⟨fun hω => lt_of_le_of_ne (not_lt.mp hω) hx,fun hω => not_not.mp hω⟩
  have hn : (∫ ω in Cᶜ, X ω ∂μ) = (1+c)/2 := by
    have h' := integral_add_compl hs h.int
    rw [hm,hQ] at h'
    linarith only [hc',h']
  have hr : μ.real Cᶜ = 1-R := by
    have h' := integral_add_compl hs (integrable_const (μ:=μ) (1:ℝ))
    rw [hR,setIntegral_const,smul_eq_mul,mul_one,integral_const,measureReal_univ_eq_one,
      one_smul] at h'
    linarith only [h']
  have hy := Ioo_subset_Icc_self hc
  have he := (h.bias c hy).trans hn.symm
  obtain ⟨w,hw,hw'⟩ := h.split c hc
  have hlow := quantile_mono h.int (h.meas c hy) hs.compl hh hv he
  have hupp := quantile_mono h.int hs.compl (h.meas c hy) hw' hw he.symm
  have hp : U c=P := by
    rw [h.formula _ hy,le_antisymm hlow hupp,hr,hc',hP]
    ring
  refine ⟨hp,?_⟩
  intro t ht
  by_cases he' : t=c
  · simp [he',hp]
  have hne : (∫ ω in H t, X ω ∂μ) ≠ ∫ ω in Cᶜ, X ω ∂μ := by
    rw [h.bias _ ht,hn]
    exact fun hh => he' (by linarith)
  have hg := FG.quantile_gain h.int (h.meas t ht) hs.compl hh hne
  rw [h.bias _ ht,hn,hr] at hg
  rw [h.formula _ ht,hP]
  field_simp
  rw [le_div_iff₀ hv]
  linarith only [hg,congrArg (v*·) hc',hc']

end Planar.XY
