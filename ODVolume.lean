import ODFrame
import ODMass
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


theorem volume_rate
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (ha : Sweep a V₁)
    (hm : FlatMid s u v F m o) :
    let G := fun j => reference hk hz (hc j)
    let S := fun j => slice (G j) (rate s F j) (a j)
    Tendsto (fun j => (volume.real (S j)-1)/rate s F j) atTop
      (𝓝 (variation (prof hk hz) V₁)) := by
  intro G S
  have hg := hl.2.2.2.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have hd : ∀ j, 0<rate s F j := hl.2.2.2.2.1
  have hs := ha.mass_limit (reference_close hk hz hc hg) hd h₀
  unfold FlatMid at hm
  have he := hs.add hm
  rw [add_zero] at he
  refine he.congr' ?_
  obtain ⟨l,hl',hb⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  filter_upwards [LV.interior_capture hk.compact hk.nonempty hc hg
    (isCompact_closedBall _ _) hb] with j hj
  have hi := mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hl') hj)
  have hu : (G j).body=move z (middle F m o u v j) := by
    unfold G reference
    rw [dif_pos hi]
    change center _ _=_
    rw [center_eq,move]
    simp only [sub_eq_add_neg,add_comm (-z)]
  change (volume.real (S j)-volume.real (G j).body)/rate s F j+
    (volume.real (middle F m o u v j)-1)/rate s F j=_
  rw [hu,move_vol]
  ring

end Planar.OD
