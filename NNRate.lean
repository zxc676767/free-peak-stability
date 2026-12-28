import NNChart
import NNPoly

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

namespace Frame
variable (F : Frame (D i))

def rate (h d : ι → ℝ) := derivWithin (fun t : ℝ => F.area (h+t • d)) (Ioi 0) 0

theorem rate_of_poly {P : Polynomial ℝ}
    (hP : Local (fun t => volume.real (cell F.rows (F.ht h+t • F.ht d))) P) :
    HasDerivWithinAt (fun t : ℝ => F.area (h+t • d)) (P.coeff 1/F.jac) (Ioi 0) 0 := by
  simpa only [area,F.linear] using hP.derivative.div_const F.jac

theorem variation [Finite ι] (hk : IsCompact (cell D h)) (hi : Facet D h i)
    (d : ι → ℝ) :
    HasDerivWithinAt (fun t : ℝ => F.area (h+t • d)) (F.rate h d) (Ioi 0) 0 := by
  obtain ⟨x,hx⟩ := F.strict hi
  obtain ⟨P,hP⟩ := original (F.compact hk) hx (F.ht d)
  have he := F.rate_of_poly hP
  unfold rate
  rw [he.derivWithin (uniqueDiffWithinAt_Ioi _)]
  exact he

end Frame

end Planar.NN
