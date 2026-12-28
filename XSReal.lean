import XSUniform
import XSColumn
import XRResult
import PZShape
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

theorem realize (hs : 0<1+2*s) (S : KG.Profile A) (hv : volume.real A=1)
    (hz : 0∈A) (hg : 0≤γ) : Tile s A γ (NL.density s (body A γ)) := by
  obtain ⟨h,_,h'⟩ := NL.realize (by decide) (adm hs) (valid S hv hz hg)
  exact ⟨h,h'⟩

theorem compress (hs : 0<1+2*s) (S : KG.Profile A) (hv : volume.real A=1)
    (hz : 0∈A) (hg : 0≤γ) (H : Tile s A γ f) :
    ∃ g, Tile s (flat A) γ g ∧ FP.dist s g ≤ FP.dist s f := by
  have h₀ : 0∈flat A := (flat_mem _).mpr ⟨0,hz,0,hz,rfl,rfl,le_rfl,(sub_zero _).symm⟩
  have hg' := realize hs (flattened S hv) (flat_vol S hv) h₀ hg
  refine ⟨_,hg',OK.Compression.dist ?_ hs⟩
  refine ⟨H.law,hg'.law,(H.peak hs S hv hg).trans (hg'.peak hs (flattened S hv)
    (flat_vol S hv) hg).symm,?_⟩
  intro y hy
  refine ⟨H.law.level_compact _,hg'.law.level_compact _,H.law.level_convex _,?_⟩
  rw [H.levels _ hy.le,hg'.levels _ hy.le,area S hv hg (T_pos s hy),
    area (flattened S hv) (flat_vol S hv) hg (T_pos s hy)]
  exact ⟨rfl,press S hv hg (T_pos s hy)⟩

def Eligible (S : KG.Profile A) (U V₁ : ℝ → ℝ) (c : ℝ) :=
  volume.real A=1 ∧ S.left=0 ∧ 0∈A ∧
  2*U c ≤ (U c+V₁ (-c))*S.width*(S.hi 0+S.lo 0) ∧
  2*U c ≤ (U c+U (-c))*S.width*(S.hi 1+S.lo 1)

theorem distance (hs : 0<1+2*s) (hq : QData s U V₁) (ha : LX.Peak U V₁ c)
    (h : Eligible S U V₁ c) (hb : 0<b) (hb' : b<S.width*U c*weight0 s 1) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ f, Tile s A γ f → b*γ ≤ FP.dist s f := by
  obtain ⟨hv,hx,hz,hl,hr⟩ := h
  have h₀ : 0∈flat A := (flat_mem _).mpr ⟨0,hz,0,hz,rfl,rfl,le_rfl,(sub_zero _).symm⟩
  have H : XR.Anchored (flattened S hv) := ⟨hx,fun _ _ => rfl,flat_vol S hv⟩
  have hB := XR.global_bound hs hq ha H hl hr
  filter_upwards [law_dist hs ha.1 (flattened S hv) (flat_vol S hv) h₀ hB hb hb',
    self_mem_nhdsWithin] with γ hj hγ
  intro f hf
  obtain ⟨g,hg,hv'⟩ := compress hs S hv hz (show 0<γ from hγ).le hf
  exact (hj _ hg).trans hv'

end Planar.XS
