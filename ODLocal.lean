import ODUniform
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


theorem samples (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (ha : Sweep a V₁)
    {l d : ℕ → ℝ} {ξ : ℕ → Space 2} {l₀ d₀ : ℝ} {x ξ₀ : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hl₀ : Tendsto l atTop (𝓝 l₀)) (hd₀ : Tendsto d atTop (𝓝 d₀))
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) :
    let G := fun j => reference hk hz (hc j)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    Samples (testCost s u v F (apex s u v F m b₀ ξ) D l d)
      (fun y => ∫ ω, integrand hk hz s u v y U V₁ l₀ d₀ x ξ₀ ω ∂σ 2) := by
  intro G D k hk' Y y hy hY
  have hv := hk'.tendsto_atTop
  have hb : Sweep (a ∘ k) V₁ := ⟨fun j => ha.1 _,fun j => ha.2.1 _,
    fun i hi => ha.2.2 (k ∘ i) (hk'.comp hi)⟩
  have ht : OC.Limit s u v (F ∘ k) (m ∘ k) (o ∘ k) (b₀ ∘ k) X₀ U := by
    obtain ⟨hf,hm,ha,hb,hδ,hK,hv',hg,hu,ht⟩ := hl
    exact ⟨hf.comp hv,fun i => hm _,fun i => ha _,fun i => hb _,fun i => hδ _,
      hK,hv',hg.comp hv,hu,fun i hi => ht (k ∘ i) (hk'.comp hi)⟩
  exact physical hs h ht hk hz (fun j => hc (k j)) hb (hx.comp hv)
    (hl₀.comp hv) (hd₀.comp hv) (hξ.comp hv) hy hY

end Planar.OD
