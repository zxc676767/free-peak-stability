import ODRaw
import ODSlices
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
open JS LP OA
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {u : ℕ → Space 2}
  {r : ℕ → ℝ} {t : ℝ} {z : Space 2}

def reference {X₀ : Set (Space 2)} (hx : PR.Solid X₀) (hz : z∈interior X₀)
    {C : Set (Space 2)} (hC : PR.Solid C) : Profile₂ :=
  if h : z∈interior C then prof hC h else prof hx hz

theorem spatial {X₀ : Set (Space 2)} (hx : ∀ j, PR.Solid (X j)) (hy : ∀ j, PR.Solid (Y j))
    (hc : ∀ j, PR.Solid (mix (X j) (Y j) (1/2)))
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hg : Tendsto (fun j => hausdorffDist X₀ (mix (X j) (Y j) (1/2))) atTop (𝓝 0))
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hs : Tracks X Y u δ id U) (hr : Tendsto r atTop (𝓝 t))
    {c : ℕ → Dual 2 → ℝ} {V : Dual 2 → ℝ} (hv : Sweep c V) :
    Tendsto (fun j => cost volume (actual (X j) (Y j) (u j) z (r j))
      (slice (reference hk hz (hc j)) (δ j) (c j)) /δ j) atTop
      (𝓝 (∫ ω, ((prof hk hz).r ω)^2 *
        |(2*t-1)*U (normal (prof hk hz) ω)-V (normal (prof hk hz) ω)| ∂σ 2)) := by
  let C j := mix (X j) (Y j) (1/2)
  let D j := reference hk hz (hc j)
  have hi : ∀ᶠ j in atTop, z∈interior (C j) := by
    obtain ⟨l,hl,hb⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
    filter_upwards [LV.interior_capture hk.compact hk.nonempty hc hg
      (isCompact_closedBall _ _) hb] with j hj
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hl) hj)
  have hh : closeTo (prof hk hz) D := by
    refine hg.congr' ?_
    filter_upwards [hi] with j hj
    unfold D reference
    rw [dif_pos hj]
    change hausdorffDist X₀ (C j) = hausdorffDist (center X₀ z) (center (C j) z)
    rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]
  have hl := Sweep.two hh hd ht (sweep_read hx hy hs hr) hv
  refine hl.congr' ?_
  filter_upwards [hi] with j hj
  rw [actual_slice (hx j) (hy j) (hc j) hj (hd j) (r j)]
  unfold C at hj
  simp only [D,reference,dif_pos hj]
  rfl

end Planar.OD
