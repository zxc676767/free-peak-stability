import ODInput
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


theorem layers (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j)) {Y : ℕ → ℝ}
    (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y))
    {g : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (hv : Sweep g V₁) :
    Tendsto (fun j => let d := Real.sqrt (V.errorV s (F j)); cost volume
      (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j))
      (slice (reference hk hz (hc j)) d (g j)) / d) atTop
      (𝓝 (∫ ω, ((prof hk hz).r ω)^2 *
        |(2*weight s u v 0 y-1)*U (nu X₀ z ω)-V₁ (nu X₀ z ω)| ∂σ 2)) := by
  obtain ⟨hf,_,ha,hb,hδ,_,_,hd,_,ht⟩ := hl
  have h₀ := ((error_limit 2 s).comp hf).sqrt
  rw [Real.sqrt_zero] at h₀
  have hw := weight_limit hs h hf hy hY
  have he := spatial ha hb hc hk hz hd hδ h₀ ht hw hv
  simp only [nu,dif_pos (show PR.Solid X₀ ∧ z∈interior X₀ from ⟨hk,hz⟩)]
  refine he.congr' ?_
  filter_upwards [hf.eventually (near_data 2 s),hf.eventually (near_cross (by decide) hs h),
    hY.eventually_const_lt hy] with j hi ha' hj
  simp only [exact_level hi.1 h ha'.1 ha'.2.1 _ _ _ hj]

end Planar.OD
