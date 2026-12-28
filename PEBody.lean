import PERepair
import PEVariation
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {s u v y : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap}
  {o b₀ : ℕ → Space 2} {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}

def shape (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → planeMap)
    (x : ℕ → Space 2) (G : ℕ → Profile₂) (a : ℕ → Dual 2 → Space 2 → ℝ) (j : ℕ) :=
  (fun w => JGTV.scale s u v (F j) • (m j).symm (w-x j)) ''
    slice (G j) (OD.rate s F j) (a j)

theorem admissible (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
    {x : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (ht : ∀ p : Dual 2, p x=supVal (prof hk hz).body p → leanAt s u v 0*U p≤V₁ p x) :
    let G := fun j => reference hk hz (hc j)
    let q := foot s u v F o b₀ z
    let b := repair G (OD.rate s F) q a
    let D := shape s u v F m q G b
    Sweep b V₁ ∧ ∀ᶠ j in atTop, PR.Solid (D j) ∧ (0:Space 2)∈D j ∧
      volume.real (D j)=(JGTV.scale s u v (F j))^2*volume.real (slice (G j) (OD.rate s F j) (b j)) := by
  intro G q b D
  have hg : closeTo (prof hk hz) G := reference_close hk hz hc hl.2.2.2.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have hd : ∀ j, 0<OD.rate s F j := hl.2.2.2.2.1
  obtain ⟨hw,hu⟩ := feet hs h hl hk hz hc
  have hb : Sweep b V₁ := repair_limit hg hd h₀ ha hw hu hx ht
  have hr := hb.solid hg hd h₀
  refine ⟨hb,?_⟩
  filter_upwards [hr,hl.1.eventually (near_data 2 s),hl.1.eventually (near_cross (by decide) hs h)]
    with j hj hi hv
  exact transformed hj (repaired G q a (hd j)) (hl.2.1 j) (scale_pos hi.1 hv.1)

theorem volume_rate
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
    (hm : FlatMid s u v F m o) :
    let G := fun j => reference hk hz (hc j)
    let S := fun j => slice (G j) (OD.rate s F j) (a j)
    Tendsto (fun j => (volume.real (S j)-1)/OD.rate s F j) atTop
      (𝓝 (variation (prof hk hz) V₁)) := by
  intro G S
  have hg := hl.2.2.2.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have hd : ∀ j, 0<OD.rate s F j := hl.2.2.2.2.1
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
  change (volume.real (S j)-volume.real (G j).body)/OD.rate s F j+
    (volume.real (middle F m o u v j)-1)/OD.rate s F j=_
  rw [hu,move_vol]
  ring

end Planar.PE
