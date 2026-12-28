import BCUMass
import BCUPositive

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCU
open Dimension NP BAP BCF BCW
variable {n : ℕ} {F K : Set (Space (n+1))}
  {e e' : NI.Chart n} {p : Space (n+1)} {b z z' : ℝ} {l : Dual (n+1)}
variable {ι : Type*} {v : ι → Dual (n+1)} {h m m' : ι → ℝ}

/-- Interpret the given mass independently of coordinates, using any vector
that increases the defining linear form by one. -/
theorem weight (hf : Facets K v h m) (i : ι) (hp : v i p=1) :
    m i=volume.real (prism (face K (v i) (h i)) p) := by
  obtain ⟨hk,_,_,E,Z,_,_,_,hz,hj,he,hm⟩ := hf
  have hc : IsClosed K := by
    have hu : K = ⋂ j, {x | v j x≤h j} := by
      ext x
      simp only [hk,mem_iInter,mem_setOf_eq]
    rw [hu]
    exact isClosed_iInter fun j => isClosed_le (v j).continuous continuous_const
  have ha : IsClosed (face K (v i) (h i)) :=
    hc.inter (isClosed_eq (v i).continuous continuous_const)
  rw [hm]
  exact ratio (b:=h i) (he i) (hj i) (hz i) (fun _ hx => hx.2) hp ha

/-- For fixed defining inequalities the projected masses are uniquely
determined. Neither the coordinate charts nor their transverse directions
need to agree. -/
theorem unique (hf : Facets K v h m) (hf' : Facets K v h m') : m=m' := by
  obtain ⟨_,_,E,_,_,_,_,_,_,he,_⟩ := hf.2
  funext i
  have hp : v i ((E i).symm (1,0))=1 := by rw [←he,(E i).apply_symm_apply]
  exact (weight hf i hp).trans (weight hf' i hp).symm

end Planar.BCU

