import ODNest
import ODPoint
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


theorem feet (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j)) :
    Sweep (wall s u v F m o b₀) (fun p => leanAt s u v 0*U p) ∧
    ∀ᶠ j in atTop, foot s u v F o b₀ z j ∈
      slice (reference hk hz (hc j)) (rate s F j) (wall s u v F m o b₀ j) := by
  obtain ⟨hf,_,ha,hb,hδ,_,_,hg,_,ht⟩ := hl
  have hu := (((offset_limit (by decide) hs h).comp hf).const_add (T s u)).neg.div_const (T s v-T s u)
  refine ⟨sweep_read ha hb ht hu,?_⟩
  obtain ⟨l,hl,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  filter_upwards [LV.interior_capture hk.compact hk.nonempty hc hg
    (isCompact_closedBall _ _) hb',hf.eventually (near_data 2 s),
    hf.eventually (near_cross (by decide) hs h)] with j hj hi ha'
  have hn := mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hl) hj)
  have h₁ := actual_slice (u := b₀ j) (ha j) (hb j) (hc j) hn (hδ j) (angle s u v F j)
  have h₂ : foot s u v F o b₀ z j ∈ actual (LU.normalized (F j) u (m j) (o j))
      (LU.normalized (F j) v (m j) (o j)) (b₀ j) z (angle s u v F j) := by
    intro p
    rw [show foot s u v F o b₀ z j+z+(2*angle s u v F j-1) • b₀ j=o j by unfold foot;abel]
    exact monotonicity hi.1 h ha'.1 ha'.2.1 (o j) p
  rw [h₁] at h₂
  unfold reference
  rw [dif_pos hn]
  exact h₂

theorem select (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      OC.Limit s u v (F ∘ k) (m ∘ k) (o ∘ k) (b₀ ∘ k) X₀ U ∧
      ∃ y∈(prof hk hz).body, Tendsto (foot s u v (F ∘ k) (o ∘ k) (b₀ ∘ k) z) atTop (𝓝 y) := by
  have hl' := hl
  obtain ⟨hf,hm,ha,hb,hδ,hK,hv,hg,hu,ht⟩ := hl
  have hc (j) : PR.Solid (middle F m o u v j) := solid_mid (ha j) (hb j)
  have hh := feet hs h hl' hk hz hc
  have h₀ := ((error_limit 2 s).comp hf).sqrt
  rw [Real.sqrt_zero] at h₀
  obtain ⟨k,hk',x,hx,hy⟩ := extract_foot (reference_close hk hz hc hg) hδ h₀ hh.1 hh.2
  refine ⟨k,hk',⟨hf.comp hk'.tendsto_atTop,fun i => hm _,fun i => ha _,fun i => hb _,
    fun i => hδ _,hK,hv,hg.comp hk'.tendsto_atTop,hu,?_⟩,x,hx,hy⟩
  exact fun l hl => ht (k ∘ l) (hk'.comp hl)

end Planar.OD
