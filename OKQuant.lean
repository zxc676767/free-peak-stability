import NBStrict

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {A : ℝ → Set Ω} {F : ℝ → ℝ} {v w : ℝ}

def cutoff (μ : Measure Ω) (U : Ω → ℝ) := ∫ x in {x | U x < 1}, U x ∂μ

def Split (μ : Measure Ω) (U : Ω → ℝ) (B : Set Ω) (v : ℝ) :=
  ∀ᵐ x ∂μ, (x∈B → U x<v) ∧ (x∉B → v<U x)

theorem tangent (h : FG.QuantileData μ U A F) (hc : c ∈ Ioo (-1:ℝ) 1)
    (hv : 0<v) (ha : Split μ U (A c) v) (hy : y ∈ Icc (-1:ℝ) 1) (hne : y ≠ c) :
    F y < F c + (1/v-1)*(y-c) := by
  have hc' := Ioo_subset_Icc_self hc
  have h₁ : (∫ ω in A y, U ω ∂μ) ≠ ∫ ω in A c, U ω ∂μ := by
    rw [h.bias _ hy,h.bias _ hc']
    exact fun he => hne (by linarith only [he])
  have h₂ := FG.quantile_gain h.int (h.meas _ hy) (h.meas _ hc') ha h₁
  rw [h.bias _ hy,h.bias _ hc'] at h₂
  rw [h.formula _ hy,h.formula _ hc']
  field_simp
  rw [lt_div_iff₀ hv]
  linarith only [h₂]

omit [IsProbabilityMeasure μ] in
theorem cutoff_le (h : FG.QuantileData μ U A F) (hc : c ∈ Ioo (-1:ℝ) 1)
    (hU : Measurable U) (hp : ∀ᵐ x ∂μ, 0≤U x)
    (ha : Split μ U (A c) v) (hv : 1≤v) : cutoff μ U ≤ (1+c)/2 := by
  have hc' := Ioo_subset_Icc_self hc
  rw [cutoff,← h.bias c hc',← integral_indicator (h.meas _ hc'),
    ← integral_indicator (measurableSet_lt hU measurable_const)]
  apply integral_mono_ae (h.int.indicator (measurableSet_lt hU measurable_const))
    (h.int.indicator (h.meas _ hc'))
  filter_upwards [hp,ha] with x hx h₁
  by_cases ha' : x ∈ A c
  · by_cases hl : U x < 1 <;> simp [ha',hl,hx]
  have hl := not_lt.mpr (hv.trans (h₁.2 ha').le)
  simp [ha',hl]

omit [IsProbabilityMeasure μ] in
theorem split_hi (h : FG.QuantileData μ U A F) (hc : c ∈ Ioo (-1:ℝ) 1)
    (hU : Measurable U) (hp : ∀ᵐ x ∂μ, 0≤U x) (hn : ∀ᵐ x ∂μ, U x≠1)
    (hh : cutoff μ U ≤ (1+c)/2) :
    ∃ v, 1≤v ∧ Split μ U (A c) v := by
  obtain ⟨v,hv,ha⟩ := h.split c hc
  by_cases hh' : 1≤v
  · exact ⟨v,hh',ha⟩
  have hv' := lt_of_not_ge hh'
  let B := {x | U x<1}
  have hm : MeasurableSet B := measurableSet_lt hU measurable_const
  have hc' := Ioo_subset_Icc_self hc
  have hi : Integrable (fun x => B.indicator U x - (A c).indicator U x) μ :=
    (h.int.indicator hm).sub (h.int.indicator (h.meas _ hc'))
  have hi' : ∀ᵐ x ∂μ, 0 ≤ B.indicator U x - (A c).indicator U x := by
    filter_upwards [hp,ha] with x hx h₁
    by_cases ha' : x∈A c
    · have hb : x∈B := (h₁.1 ha').trans hv'
      simp [ha',hb]
    by_cases hb : x∈B <;> simp [ha',hb,hx]
  have he := (integral_eq_zero_iff_of_nonneg_ae hi' hi).mp
    (le_antisymm (by
      rw [integral_sub (h.int.indicator hm) (h.int.indicator (h.meas _ hc')),
        integral_indicator hm,integral_indicator (h.meas _ hc'),h.bias _ hc']
      exact sub_nonpos.mpr hh) (integral_nonneg_of_ae hi'))
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [ha,he,hn] with x hx he' hn'
  refine ⟨fun hx' => (hx.1 hx').trans hv',fun hx' => lt_of_le_of_ne ?_ hn'.symm⟩
  by_contra! hb
  rw [indicator_of_mem (show x∈B from hb),indicator_of_not_mem hx',sub_zero] at he'
  exact (hv.trans (hx.2 hx')).ne' he'

theorem median_side (h : FG.QuantileData μ U A F)
    (hU : Measurable U) (hp : ∀ᵐ x ∂μ, 0≤U x) (hn : ∀ᵐ x ∂μ, U x≠1)
    (hh : cutoff μ U ≤ 1/2)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hx : 0≤c) (hlt : c<y) :
    F y < F c := by
  obtain ⟨v,hv,ha⟩ := split_hi h hc hU hp hn (by linarith only [hx,hh])
  have h₁ := zero_lt_one.trans_le hv
  exact (tangent h hc h₁ ha hy hlt.ne').trans_le (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one h₁).mpr hv))
      (sub_nonneg.mpr hlt.le)))

end Planar.OK
