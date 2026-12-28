import ODLayers
import ODAffine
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


theorem reference_close {C : ℕ → Set (Space 2)} (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (C j)) (hg : Tendsto (fun j => hausdorffDist X₀ (C j)) atTop (𝓝 0)) :
    closeTo (prof hk hz) (fun j => reference hk hz (hc j)) := by
  obtain ⟨l,hl,hb⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  refine hg.congr' ?_
  filter_upwards [LV.interior_capture hk.compact hk.nonempty hc hg
    (isCompact_closedBall _ _) hb] with j hj
  have hi := mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hl) hj)
  unfold reference
  rw [dif_pos hi]
  change hausdorffDist X₀ (C j) = hausdorffDist (center X₀ z) (center (C j) z)
  rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]

def rate (s : ℝ) (F : ℕ → Space 2 → ℝ) (j : ℕ) := Real.sqrt (V.errorV s (F j))

theorem common (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j)) {Y : ℕ → ℝ}
    (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (hv : Sweep a V₁)
    {α : ℕ → ℝ} {d : ℝ} {x : Space 2} {z₁ : ℕ → Space 2}
    (hd : Tendsto α atTop (𝓝 d)) (hx : Tendsto z₁ atTop (𝓝 x)) :
    let G := fun j => reference hk hz (hc j)
    Tendsto (fun j => cost volume (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j))
      (imageLevel G (rate s F) α z₁ a j) / rate s F j) atTop
      (𝓝 (∫ ω, let p := nu X₀ z ω; ((prof hk hz).r ω)^2 *
                  |(2*weight s u v 0 y-1)*U p-(d*supVal (prof hk hz).body p+V₁ p+p x)| ∂σ 2)) := by
  intro G
  have hh : closeTo (prof hk hz) G :=
    reference_close hk hz hc hl.2.2.2.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have ht : Tendsto (rate s F) atTop (𝓝 0) := h₀
  have hv' := adapt hh ht hv hd hx
  have hi := (ht.mul hd).const_add 1
  rw [zero_mul,add_zero] at hi
  refine (layers hs h hl hk hz hc hy hY hv').congr' ?_
  filter_upwards [hi.eventually_const_lt zero_lt_one] with j hj
  rw [image_eq G z₁ a hj]
  rfl

end Planar.OD
