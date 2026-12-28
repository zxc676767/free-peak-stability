import KMDomain
import JWVolume

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ t c r : ℝ}

namespace Prism

def solid (f : Face → ℝ) : Set E := {x | ∀ j, outer j x ≤ f j}
def shift (f : Face → ℝ) : E := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => f (false,i))
def X (f : Face → ℝ) := f (true,2) + f (false,2) - a*f (false,0) - k*f (false,1)
def Y (f : Face → ℝ) := f (true,1) + f (false,1) - b*f (false,0)
def Z (f : Face → ℝ) := f (true,0) + f (false,0)

theorem translate (f : Face → ℝ) :
    solid f = (fun q => q + shift f) ⁻¹' cut (X f) (Y f) (Z f) := by
  ext x
  have hs (j : Fin 3) : (x+shift f) j = x j + f (false,j) := rfl
  have aux (g h j : ℝ) : ![g,h,j] 2 = j := rfl
  simp only [solid,cut,mem_setOf_eq,mem_preimage,mem_Icc,hs,X,Y,Z,Face,Prod.forall,
    Bool.forall_bool,Fin.forall_fin_succ]
  norm_num [outer,aux]
  change ((-x 0 ≤ f (false,0) ∧ -x 1 ≤ f (false,1) ∧ -x 2 ≤ f (false,2)) ∧ _) ↔ _
  constructor <;> intro h
  all_goals repeat' apply And.intro
  all_goals linarith

theorem measurable (f : Face → ℝ) : MeasurableSet (solid f) := by
  rw [translate]
  exact (closed ..).measurableSet.preimage (by fun_prop)

theorem finite (f : Face → ℝ) : volume (solid f) ≠ ∞ := by
  rw [translate,measure_preimage_add_right]
  exact (compact ..).measure_lt_top.ne

theorem formula {f : Face → ℝ} (hx : 0 ≤ X f) (hy : 0 ≤ Y f+b*Z f) (hz : 0 ≤ Z f) :
    volume.real (solid f) = cubic (X f) (Y f) (Z f) := by
  rw [translate,Measure.real,measure_preimage_add_right]
  exact cut_volume hx hy hz

end Prism

end Planar.JW.Patch
