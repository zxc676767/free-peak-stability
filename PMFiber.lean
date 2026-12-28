import PMResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PM
open Dimension NP NJ LD OD
variable {γ : Dir 2 → ℝ} {R : ℝ}

/-- For an arbitrary measurable group of normals the pullback may only
be null-measurable. Use a measurable representative before restricting. -/
theorem subset_integral (G : Profile₂) {A : Set (Dual 2)} (ha : MeasurableSet A)
    (f : Dir 2 → ℝ) :
    (∫ ω, if normal G ω∈A then f ω else 0 ∂σ 2) =
      ∫ ω in normal G ⁻¹' A, f ω ∂σ 2 := by
  have hn := norm_meas G
  have he : (hn.mk (normal G) ⁻¹' A) =ᵐ[σ 2] (normal G ⁻¹' A) := by
    filter_upwards [hn.ae_eq_mk] with ω hω
    change (hn.mk (normal G) ω∈A)=(normal G ω∈A)
    rw [hω]
  rw [← setIntegral_congr_set he,← integral_indicator (hn.measurable_mk ha)]
  apply integral_congr_ae
  filter_upwards [hn.ae_eq_mk] with ω hω
  simp only [indicator,mem_preimage,hω]

theorem fiber_integral (G : Profile₂) (p : Dual 2) (f : Dir 2 → ℝ) :
    (∫ ω, if normal G ω=p then f ω else 0 ∂σ 2) =
      ∫ ω in normal G ⁻¹' {p}, f ω ∂σ 2 :=
  subset_integral G (measurableSet_singleton p) f

theorem fiber_pos (G : Profile₂) (p : Dual 2) :
    ∀ᵐ ω ∂σ 2, normal G ω=p →
      0<(∫ η, if normal G η=p then (G.r η)^2 else 0 ∂σ 2) := by
  rw [fiber_integral]
  let S := normal G ⁻¹' {p}
  have hs : NullMeasurableSet S (σ 2) := (norm_meas G).nullMeasurable (measurableSet_singleton p)
  have hn : 0 ≤ᵐ[(σ 2).restrict S] (fun η => (G.r η)^2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  rcases (integral_nonneg_of_ae hn).eq_or_lt with he | ht
  · have hz := (setIntegral_eq_zero_iff_of_nonneg_ae hn
      (radial_weight G).int.integrableOn).mp he.symm
    filter_upwards [(ae_restrict_iff'₀ hs).mp hz,(radial_weight G).pos] with ω hx hy
    intro hp
    exact False.elim (hy.ne' (hx hp))
  exact Eventually.of_forall fun _ _ => ht

theorem fiber (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) (p : Dual 2) :
    ∀ᵐ ω ∂σ 2, normal G ω=p →
      (∫ η, if normal G η=p then (G.r η)^2*γ η else 0 ∂σ 2) =
        (∫ η, if normal G η=p then (G.r η)^2 else 0 ∂σ 2)*average G γ ω := by
  obtain ⟨f,_,hf⟩ := factor G γ
  filter_upwards [hf] with ω hω
  intro hp
  rw [fiber_integral,← preserve_set G hm hb (measurableSet_singleton p),
    ← fiber_integral,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hf] with η hη
  by_cases h : normal G η=p
  · simp only [h,if_true,hη,hω,Function.comp_apply,hp]
  simp only [if_neg h,zero_mul]

end Planar.PM
