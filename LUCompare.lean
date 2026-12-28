import LNCover
import LOMap
import LQResult
import LREnergy
import LTBase
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

/-- The estimate on the normalized pair follows by testing the
transport gradients on the whole Minkowski midpoint. -/
theorem compare (n : ℕ) : LT.Compare n := by
  intro r hr R hR
  refine ⟨LQ.coeff n r R*2,mul_pos (LQ.coeff_pos n hr hR) (by norm_num),?_⟩
  intro A B ha hb hA hB C hv hv' hi ho
  have hc : IsCompact C := (ha.compact.smul _).add (hb.compact.smul _)
  have cc : Convex ℝ C := (ha.convex.smul _).add (hb.convex.smul _)
  obtain ⟨f,g,h⟩ := LN.potential_exists ha.compact hb.compact ha.convex hA hB
  obtain ⟨X,Y,hx,hl,hl',he,hs,hm⟩ := LO.transport ha h
  have hD := LR.energy hc hv' hl hl' he hs hm
  have hh : X '' C ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact hx x
  obtain ⟨w,hw⟩ := LQ.finish ha.compact ha.convex hc cc hv hv' hr hR hi ho hl hh hD
  exact ⟨w,hw.trans_eq (by ring)⟩

end Planar.LU
