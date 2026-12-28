import ONPhysical
import ONLimit

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : Set (Space (m+2))} {δ : ℝ}

/-- A geometric realization of the whole interval. A sequence can use
different numbers of facets, rows and coordinate frames at every index. -/
structure Data (U V : Set (Space (m+2))) where
  ι : Type
  [finite : Fintype ι]
  D : ι → Space (m+2) →L[ℝ] ℝ
  h : ι → ℝ
  w : ι → ℝ
  H : Fan U V D h w
  F : ∀ i, NN.Frame (D i)
  P : Polynomial ℝ
  deg : P.natDegree≤m+2
  path : ∀ t∈Icc (0:ℝ) 1, P.eval t=volume.real (segment U V t)

attribute [instance] Data.finite

theorem data_exists (ha : PR.Solid U) (hb : PR.Solid V)
    (ha' : Polytope U) (hb' : Polytope V) : Nonempty (Data U V) := by
  obtain ⟨ι,hι,D,h,w,H⟩ := common ha hb ha' hb'
  obtain ⟨P,hd,hP⟩ := H.polynomial_path
  exact ⟨ι,D,h,w,H,fun i => Classical.choice (NN.frame_exists (H.nonzero i)),P,hd,hP⟩

namespace Data
variable (G : Data U V)

def first (δ t : ℝ) := NN.mean G.F (offset G.h G.w t) (δ⁻¹ • (G.w-G.h))

def energy (δ t : ℝ) := NN.energy G.F (offset G.h G.w t) (δ⁻¹ • (G.w-G.h))

theorem first_eq (δ : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    G.first δ t=logSlope m G.P t/δ := (G.H.normalized G.F G.path ht δ).1

theorem energy_eq (δ : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    G.energy δ t=curvature m G.P t/δ^2 := (G.H.normalized G.F G.path ht δ).2

theorem nn (δ : ℝ) (ht : t∈Ioo (0:ℝ) 1) : 0≤G.energy δ t := by
  rw [energy,energy_normalize]
  exact div_nonneg (G.H.nonnegative G.F ht) (sq_nonneg _)

theorem secant (hδ : 0<δ) (hu : 0≤u) (hv : v≤1) (ht : t∈Ioo u v) :
    ∃ r∈Ioo u v, size U V t=chord (size U V) u v t+
      ((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*size U V r*δ^2*G.energy δ r := by
  obtain ⟨r,hr,he⟩ := G.H.exact G.F hu hv ht
  refine ⟨r,hr,?_⟩
  rw [he,energy,energy_normalize]
  field_simp
  ring

end Data

end Planar.ON
