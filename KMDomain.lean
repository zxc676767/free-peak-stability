import KMFacets

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

def slab (i : Face) (T δ : ℝ) : Set E :=
  {x | base i-δ < outer i x ∧ outer i x ≤ base i+δ ∧
    ∀ j, j ≠ i → outer j x ≤ (if j.1 then T else -12*δ)}

def region (i : Face) (α δ : ℝ) : Set E :=
  if i.1 then slab i (1-12*δ) δ else slab i (1-12*δ) δ \ slab i α δ

def weight (i : Face) : ℝ :=
  if i.1 then ![A1,Warp.Q,Warp.P] i.2 else ![A0,Warp.L,Warp.P] i.2

def factor (i : Face) (α : ℝ) : ℝ :=
  if i.1 then 1 else 1-α^2
end Planar.JW.Patch
