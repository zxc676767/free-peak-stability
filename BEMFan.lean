import BDKResult
import BEMFacet
import BEGBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h w μ g : ι → ℝ}

omit [Fintype ι] in
theorem complete (hk : PR.Solid K) (he : cell l h=K)
    (hF : ∀ i, NI.Facet l h i) (F : ∀ i, NN.Frame (l i)) :
    BCW.Facets K l h (fun i => (F i).area h) := by
  subst K
  obtain ⟨o,ho⟩ := BDK.strict hk hF
  choose q hq hs using hF
  refine ⟨fun _ => Iff.rfl,q,o,fun i => (F i).e,fun i => (F i).jac,ho,hq,hs,
    fun i => (F i).pos,fun i => (F i).scale,fun i => (F i).eq,fun i => ?_⟩
  dsimp only
  rw [NN.Frame.area,←BDF.chart_eq]
  rfl

theorem layers (H : Fan K X l h w) (F : ∀ i, NN.Frame (l i)) (hy : PR.Solid Y)
    (ht : 0<t) :
    lin (K+t • X) Y=∑ i,(F i).area (h+t • w)*supVal Y (l i) := by
  have hk := sum_solid H.left (solid_scaled H.right ht)
  exact facets hk (complete hk (BEG.cell_add H ht.le) (BEG.facets H ht) F) hy

end Planar.BEM
