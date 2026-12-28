import ORScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension NI ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

open OP
def weight (C D : Set (Space n)) (x : Space n) := gauge D x / gauge C x
theorem weight_pos (hc : PR.Solid C) (hc₀ : 0∈interior C)
    (hd : PR.Solid D) (hd₀ : 0∈interior D) (hx : x≠0) : 0<weight C D x :=
  div_pos (gauge_good hd hd₀ hx) (gauge_good hc hc₀ hx)

variable [Nontrivial (Space n)]
theorem gauge_radial (hk : PR.Solid K) (hz : 0∈interior K) (hu : ∀ j, PR.Solid (U j))
    (h₀ : ∀ j, 0∈interior (U j)) (h : Near K U) :
    ∀ᵐ ω : Dir n ∂σ n, Tendsto (fun j => gauge (U j) ω.1) atTop (𝓝 (gauge K ω.1)) := by
  filter_upwards [(h.normals hk hu hz).1,sphere_touch hk hz,
    ae_all_iff.mpr (fun j => sphere_touch (hu j) (h₀ j))] with ω h₁ h₂ h₃
  rw [←h₂.eq]
  refine (((ContinuousLinearMap.apply ℝ ℝ ω.1).continuous.tendsto _).comp h₁).congr' ?_
  exact Eventually.of_forall fun j => (h₃ j).eq

theorem weight_limit (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (h₁ : ∀ j, 0∈interior (U j)) (h₂ : ∀ j, 0∈interior (V j))
    (hU : Near K U) (hV : Near K V) :
    ∀ᵐ ω : Dir n ∂σ n, Tendsto (fun j => weight (U j) (V j) ω.1) atTop (𝓝 1) := by
  filter_upwards [gauge_radial hk hz hu h₁ hU,gauge_radial hk hz hv h₂ hV] with ω h h'
  have hg := (gauge_good hk hz (dir_nz ω)).ne'
  simpa only [div_self hg] using h'.div h hg

omit [Nontrivial (Space n)] in
theorem weight_cont (ha : PR.Solid A) (hb : PR.Solid B)
    (ha₀ : 0∈interior A) (hb₀ : 0∈interior B) :
    Continuous (fun ω : Dir n => weight A B ω.1) :=
  ((continuous_gauge hb.convex (mem_interior_iff_mem_nhds.mp hb₀)).comp continuous_subtype_val).div
    ((continuous_gauge ha.convex (mem_interior_iff_mem_nhds.mp ha₀)).comp continuous_subtype_val)
    fun ω => (gauge_good ha ha₀ (dir_nz ω)).ne'

end Planar.OR
