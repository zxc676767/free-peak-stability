import BEMLinear
import BDWDefect
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h w μ g : ι → ℝ}

theorem facets (hk : PR.Solid K) (hf : BCW.Facets K l h μ) (hx : PR.Solid X) :
    lin K X=∑ i,μ i*supVal X (l i) := by
  let g := fun i => supVal X (l i)
  have he : ∀ i,g i=supVal X (l i) := fun _ => rfl
  obtain ⟨_,_,hh⟩ := BDW.sandwich hf hx he
  have ht := BDW.subtract (BDW.first hk.compact hf g) (first hk hx) (by
    filter_upwards [self_mem_nhdsWithin] with t hu
    exact ⟨BDW.compact hk.compact hf g t,hk.compact.add (hx.compact.smul t),(hh t hu).2.2⟩)
  exact (sub_eq_zero.mp (tendsto_nhds_unique ht (BDW.defect hk hf hx he))).symm

end Planar.BEM
