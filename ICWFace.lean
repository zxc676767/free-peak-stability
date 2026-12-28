import ICWContact
import Mathlib.Analysis.Convex.KreinMilman
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICW
open Dimension ND NP NJ OP OQ BL HG QC YJ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {b : ℝ} {x p u v : Space n}

/-- The intersection of all selected supporting faces through the point.
No measurability hypothesis on the indexing set is needed. -/
def face (K : Set (Space n)) (p : Space n) :=
  {x ∈ K | contact K p ⊆ contact K x}

theorem face_compact (hk : IsCompact K) (p : Space n) : IsCompact (face K p) := by
  have h : face K p = K ∩ ⋂ ω ∈ contact K p, {x : Space n | nu K 0 ω x = 1} := by
    ext x
    simp only [face,contact,mem_setOf_eq,mem_inter_iff,mem_iInter,subset_def]
  rw [h]
  exact hk.inter_right (isClosed_biInter fun ω _ => isClosed_eq (nu K 0 ω).continuous continuous_const)

theorem face_extreme (K : Set (Space n)) (p : Space n) : IsExtreme ℝ K (face K p) := by
  refine ⟨fun _ hx => hx.1,?_⟩
  intro u hu v hv x hx he
  have hy : contact K p ⊆ contact K x := hx.2
  rw [contact_segment hu hv he] at hy
  exact ⟨⟨hu,hy.trans inter_subset_left⟩,⟨hv,hy.trans inter_subset_right⟩⟩

/-- Every marked point is dominated by an extreme point for all angular
directions simultaneously. -/
theorem extreme_contact (hk : IsCompact K) (hp : p∈K) :
    ∃ x ∈ K.extremePoints ℝ, contact K p ⊆ contact K x := by
  obtain ⟨x,hx⟩ := (face_compact hk p).extremePoints_nonempty ⟨p,hp,Subset.rfl⟩
  exact ⟨x,(face_extreme K p).extremePoints_subset_extremePoints hx,hx.1.2⟩

end Planar.ICW
