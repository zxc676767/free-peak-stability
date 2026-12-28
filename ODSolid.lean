import ODFitLimit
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


theorem transformed {D : Set (Space 2)} {k : ℝ} (hd : PR.Solid D) (hx : z∈D)
    (he : MeasurePreserving e volume volume) (hk : 0<k) :
    let A := (fun w => k • e.symm (w-z)) '' D
    PR.Solid A ∧ (0:Space 2)∈A ∧ volume.real A = k^2*volume.real D := by
  intro A
  let B := move z D
  have hb : PR.Solid B := translated hd z
  have h₀ : A=k • (e ⁻¹' B) := by
    have h₁ : e ⁻¹' B=e.symm '' B := by
      ext x
      constructor
      · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
      rintro ⟨y,hy,rfl⟩
      simpa using hy
    rw [h₁]
    change A=(fun w => k • w) '' (e.symm '' B)
    simp only [A,B,move,image_image]
  have hv : volume.real A=k^2*volume.real D := by
    rw [h₀]
    have h := BL.shell_vol (e ⁻¹' B) 0 hk.le
    rw [LH.vol_pull he hb.compact] at h
    simpa only [BL.shell,zero_add,B,move_vol] using h
  have h₁ := (LH.body hb).pull e
  have h₂ : LH.Body A := h₀.symm ▸ h₁.smul k
  exact ⟨⟨h₂.compact,h₂.convex,by rw [hv];exact mul_pos (pow_pos hk 2) hd.pos⟩,
    ⟨z,hx,by simp⟩,hv⟩

theorem admissible (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → ℝ} {V₁ : Dual 2 → ℝ} (ha : Sweep a V₁)
    {x : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (ht : ∀ p : Dual 2, p x=supVal (prof hk hz).body p → leanAt s u v 0*U p≤V₁ p) :
    let G := fun j => reference hk hz (hc j)
    let q := foot s u v F o b₀ z
    let b := repair G (rate s F) q a
    let D := shape s u v F m q G b
    Sweep b V₁ ∧ ∀ᶠ j in atTop, PR.Solid (D j) ∧ (0:Space 2)∈D j ∧
      volume.real (D j)=(JGTV.scale s u v (F j))^2*volume.real (slice (G j) (rate s F j) (b j)) := by
  intro G q b D
  have hg : closeTo (prof hk hz) G := reference_close hk hz hc hl.2.2.2.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have hd : ∀ j, 0<rate s F j := hl.2.2.2.2.1
  obtain ⟨hw,hu⟩ := feet hs h hl hk hz hc
  have hb : Sweep b V₁ := repair_limit hg hd h₀ ha hw hu hx ht
  obtain ⟨_,_,hr⟩ := hb.vary hg hd h₀
  refine ⟨hb,?_⟩
  filter_upwards [hr,hl.1.eventually (near_data 2 s),hl.1.eventually (near_cross (by decide) hs h)]
    with j hj hi hv
  obtain ⟨J,hJ,_⟩ := hj
  exact transformed (hJ ▸ solid J) (repaired G q a (hd j)) (hl.2.1 j) (scale_pos hi.1 hv.1)

end Planar.OD
