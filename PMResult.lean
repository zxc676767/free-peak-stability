import PMOrder
import PIIntegrable
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PM
open Dimension NP NJ LD OD
variable {G : Profile₂} {γ : Dir 2 → ℝ} {V : Dual 2 → ℝ} {R C : ℝ} {A B : Set (Dual 2)}

theorem radial_weight (G : Profile₂) : Weight (σ 2) (fun ω => (G.r ω)^2) := by
  refine ⟨?_,G.ray.mono fun _ h => pow_pos h.1 2⟩
  exact (PI.density_int G (U:=fun _ => 1) continuous_const).congr
    (Eventually.of_forall fun ω => mul_one _)

/-- Conditional average given the outer normal, with radial area weight. -/
def average (G : Profile₂) (γ : Dir 2 → ℝ) : Dir 2 → ℝ :=
  mean (fun ω => (G.r ω)^2) (norm_meas G) γ

theorem meas (G : Profile₂) (γ : Dir 2 → ℝ) : Measurable (average G γ) :=
  mean_meas _ _ _

theorem factor (G : Profile₂) (γ : Dir 2 → ℝ) :
    ∃ f : Dual 2 → ℝ, Measurable f ∧ average G γ =ᵐ[σ 2] f ∘ normal G :=
  mean_factor _ _ _

theorem bound (G : Profile₂) (hr : 0≤R) (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) :
    ∀ᵐ ω ∂σ 2, |average G γ ω|≤R :=
  (radial_weight G).mean_bound (norm_meas G) hr hb

theorem preserve_meas (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) (hv : Measurable V) (hi : Integrable (PG.density G V) (σ 2)) :
    (∫ ω, average G γ ω * PG.density G V ω ∂σ 2) = ∫ ω, γ ω * PG.density G V ω ∂σ 2 :=
  (radial_weight G).preserve (norm_meas G) hm hb hv hi

theorem preserve (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) (hv : Continuous V) :
    (∫ ω, average G γ ω * PG.density G V ω ∂σ 2) = ∫ ω, γ ω * PG.density G V ω ∂σ 2 :=
  preserve_meas G hm hb hv.measurable (PI.density_int G hv)

theorem preserve_set (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) (ha : MeasurableSet A) :
    (∫ ω in normal G ⁻¹' A, (G.r ω)^2 * average G γ ω ∂σ 2) =
      ∫ ω in normal G ⁻¹' A, (G.r ω)^2 * γ ω ∂σ 2 := by
  have h := radial_weight G
  have hn := norm_meas G
  have he : (hn.mk (normal G) ⁻¹' A) =ᵐ[σ 2] (normal G ⁻¹' A) := by
    filter_upwards [hn.ae_eq_mk] with ω hω
    change (hn.mk (normal G) ω∈A)=(normal G ω∈A)
    rw [hω]
  have hh := h.set_eq hn hm hb ha 1 0
  rw [h.set_integral,setIntegral_congr_set he] at hh
  simpa only [one_mul,add_zero] using hh

theorem upper_on (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) (hB : MeasurableSet B)
    (ht : ∀ A, MeasurableSet A → A⊆B → (∫ ω in normal G ⁻¹' A, (G.r ω)^2*(γ ω-C) ∂σ 2)≤0) :
    ∀ᵐ ω ∂σ 2, normal G ω∈B → average G γ ω≤C :=
  (radial_weight G).upper_on (norm_meas G) hm hb hB ht

theorem upper (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R)
    (ht : ∀ A, MeasurableSet A → (∫ ω in normal G ⁻¹' A, (G.r ω)^2*(γ ω-C) ∂σ 2)≤0) :
    ∀ᵐ ω ∂σ 2, average G γ ω≤C :=
  (upper_on G hm hb MeasurableSet.univ (fun A ha _ => ht A ha)).mono fun _ h => h (mem_univ _)

theorem lower_on (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) (hB : MeasurableSet B)
    (ht : ∀ A, MeasurableSet A → A⊆B → 0≤(∫ ω in normal G ⁻¹' A, (G.r ω)^2*(γ ω-C) ∂σ 2)) :
    ∀ᵐ ω ∂σ 2, normal G ω∈B → C≤average G γ ω :=
  (radial_weight G).lower_on (norm_meas G) hm hb hB ht

theorem lower (G : Profile₂) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R)
    (ht : ∀ A, MeasurableSet A → 0≤(∫ ω in normal G ⁻¹' A, (G.r ω)^2*(γ ω-C) ∂σ 2)) :
    ∀ᵐ ω ∂σ 2, C≤average G γ ω :=
  (lower_on G hm hb MeasurableSet.univ (fun A ha _ => ht A ha)).mono fun _ h => h (mem_univ _)

end Planar.PM
