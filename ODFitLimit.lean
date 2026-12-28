import ODVertex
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


def integrand (hk : PR.Solid X₀) (hz : z∈interior X₀) (s u v y : ℝ) (U V₁ : Dual 2 → ℝ)
    (l d : ℝ) (x ξ : Space 2) (ω : Dir 2) :=
  let p := nu X₀ z ω
  let r := l+d/T s y
  ((prof hk hz).r ω)^2 * |(2*weight s u v 0 y-1)*U p-
    (r*supVal (prof hk hz).body p+V₁ p+p ((T s y)⁻¹ • ξ-r • x))|

theorem fit_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (ha : Sweep a V₁)
    {l d Y : ℕ → ℝ} {ξ : ℕ → Space 2} {l₀ d₀ : ℝ} {x ξ₀ : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hl₀ : Tendsto l atTop (𝓝 l₀)) (hd₀ : Tendsto d atTop (𝓝 d₀))
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y)) :
    let G := fun j => reference hk hz (hc j)
    Tendsto (fun j => cost volume (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j))
      (fitLevel s u v F o b₀ z G a l d ξ Y j) / rate s F j) atTop
      (𝓝 (∫ ω, integrand hk hz s u v y U V₁ l₀ d₀ x ξ₀ ω ∂σ 2)) := by
  intro G
  have ht := (((T_continuous s).tendsto y).comp hY).add ((offset_limit (by decide) hs h).comp hl.1)
  rw [add_zero] at ht
  have hr := hl₀.add (hd₀.div ht (T_pos s hy).ne')
  have hv := ((ht.inv₀ (T_pos s hy).ne').smul hξ).sub (hr.smul hx)
  exact common hs h hl hk hz hc hy hY ha hr hv

end Planar.OD
