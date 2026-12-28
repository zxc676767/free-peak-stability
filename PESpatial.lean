import PEAffine
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {s u v y : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap}
  {o b₀ : ℕ → Space 2} {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}

open JS LP OA
variable {X Y : ℕ → Set (Space 2)} {u₀ : ℕ → Space 2} {r : ℕ → ℝ} {t : ℝ}

theorem spatial {X₀ : Set (Space 2)} (hx : ∀ j, PR.Solid (X j)) (hy : ∀ j, PR.Solid (Y j))
    (hc : ∀ j, PR.Solid (mix (X j) (Y j) (1/2)))
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hg : Tendsto (fun j => hausdorffDist X₀ (mix (X j) (Y j) (1/2))) atTop (𝓝 0))
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hs : Tracks X Y u₀ δ id U) (hr : Tendsto r atTop (𝓝 t))
    {c : ℕ → Dual 2 → Space 2 → ℝ} {V : Dual 2 → Space 2 → ℝ} (hv : Sweep c V) :
    Tendsto (fun j => cost volume (actual (X j) (Y j) (u₀ j) z (r j))
      (slice (reference hk hz (hc j)) (δ j) (c j)) /δ j) atTop
      (𝓝 (∫ ω, ((prof hk hz).r ω)^2 *
        |(2*t-1)*U (normal (prof hk hz) ω)-traceAt (prof hk hz) V ω| ∂σ 2)) := by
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
  have hl := (Sweep.both hh hd ht (.lift (sweep_read hx hy hs hr)) hv).2
  refine hl.congr' ?_
  filter_upwards [hi] with j hj
  rw [actual_slice (hx j) (hy j) (hc j) hj (hd j) (r j)]
  unfold C at hj
  simp only [D,reference,dif_pos hj]
  rfl

theorem layers (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j)) {Y : ℕ → ℝ}
    (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y))
    {g : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (hv : Sweep g V₁) :
    Tendsto (fun j => let d := Real.sqrt (V.errorV s (F j)); cost volume
      (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j))
      (slice (reference hk hz (hc j)) d (g j)) / d) atTop
      (𝓝 (∫ ω, ((prof hk hz).r ω)^2 *
        |(2*weight s u v 0 y-1)*U (nu X₀ z ω)-traceAt (prof hk hz) V₁ ω| ∂σ 2)) := by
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

theorem common (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j)) {Y : ℕ → ℝ}
    (hy : 0<y) (hY : Tendsto Y atTop (𝓝 y))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (hv : Sweep a V₁)
    {α : ℕ → ℝ} {d : ℝ} {x : Space 2} {z₁ : ℕ → Space 2}
    (hd : Tendsto α atTop (𝓝 d)) (hx : Tendsto z₁ atTop (𝓝 x)) :
    let G := fun j => reference hk hz (hc j)
    Tendsto (fun j => cost volume (positioned s u v (F j) (m j) (o j) (b₀ j) z (Y j))
      (imageLevel G (OD.rate s F) α z₁ a j) / OD.rate s F j) atTop
      (𝓝 (∫ ω, let p := nu X₀ z ω; ((prof hk hz).r ω)^2 *
                  |(2*weight s u v 0 y-1)*U p-(d*supVal (prof hk hz).body p+V₁ p ((prof hk hz).r ω • ω.1)+p x)| ∂σ 2)) := by
  intro G
  have hh : closeTo (prof hk hz) G :=
    reference_close hk hz hc hl.2.2.2.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have ht : Tendsto (OD.rate s F) atTop (𝓝 0) := h₀
  have hv' := adapt hh ht hv hd hx
  have hi := (ht.mul hd).const_add 1
  rw [zero_mul,add_zero] at hi
  have he := layers hs h hl hk hz hc hy hY hv'
  simp only [traceAt,nu,dif_pos (show PR.Solid X₀ ∧ z∈interior X₀ from ⟨hk,hz⟩)] at he ⊢
  refine he.congr' ?_
  filter_upwards [hi.eventually_const_lt zero_lt_one] with j hj
  rw [image_eq G z₁ a hj]
  rfl

end Planar.PE
