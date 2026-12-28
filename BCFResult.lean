import BCFZone
import BCFPatch

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCF
open Dimension ND NP NJ BAP
variable {n : ℕ} {ι : Type*} {r t : ℝ}

variable {K : Set (Space (n+1))} {l : ι → Dual (n+1)} {h : ι → ℝ}
  {a x : Space (n+1)} {q : ι → Space (n+1)} {i j : ι}
  {e : ι → NI.Chart n} {z : ι → ℝ}


/-- Simultaneous exhaustion of every projected facet of a finite intersection
of halfspaces by disjoint compact prisms. The same contraction ratio is used
on each face. At contact faces the ambient zones are stable under positive
contraction about zero, as proved by `zone_contract`. -/
theorem exhaust [Fintype ι]
    (hK : PR.Solid K) (hk : ∀ x, x∈K ↔ ∀ i, l i x≤h i)
    (ha : ∀ i, l i a<h i) (hq : ∀ i, l i (q i)=h i) (hs : ∀ i j, j≠i → l j (q i)<h j)
    (hz : ∀ i, 0<z i) (hj : ∀ i, Jacobian (e i) (z i))
    (he : ∀ i x, (e i x).1=l i x) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ w : ∀ i, BBF.Patch K (l i),
      (∀ i, (w i).q=q i) ∧ (∀ i, (w i).e=e i) ∧ (∀ i, (w i).z=z i) ∧
      (∀ i, (w i).region ⊆ zone l h a i) ∧
      Pairwise (Disjoint on fun i => (w i).region) ∧
      ∀ i, volume.real (w i).F=t^n*volume.real (tangential (e i) (face K (l i) (h i))) := by
  choose w h₁ h₂ h₃ hr hv using
    fun i => patch_exists hK hk ha (hq i) (hs i) (hz i) (hj i) (he i) ht
  refine ⟨w,h₁,h₂,h₃,hr,?_,hv⟩
  intro i j hij
  exact (zone_disjoint l h a hij).mono (hr i) (hr j)

end Planar.BCF