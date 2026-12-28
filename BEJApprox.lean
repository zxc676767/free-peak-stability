import BEYShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEJ
open Dimension ND NI NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r ε : ℝ} {F : Dir (m+2) → ℝ}

/-- Retain a finite list of supporting hyperplanes exactly while
circumscribing the entire convex body by a polytope. -/
theorem approximate {n : ℕ} {ι : Type} [Finite ι] {Y : Set (Space n)}
    (hy : PR.Solid Y) (l : ι → Dual n) (he : 0<ε) :
    ∃ P, PR.Solid P ∧ ON.Polytope P ∧ Y ⊆ P ∧
      (∀ i, supVal P (l i) = supVal Y (l i)) ∧ hausdorffDist Y P ≤ ε := by
  obtain ⟨T,ht,hp,hyt,hty⟩ := OQ.outer hy isOpen_thickening (self_subset_thickening he Y)
  let w := fun i => supVal Y (l i)
  let P := T ∩ cell l w
  have hyP : Y ⊆ P := fun x hx => ⟨hyt hx,fun i => sup_mem hy hx (l i)⟩
  have hP : PR.Solid P := by
    have hc := ht.compact.inter_right (NI.closed l w)
    exact ⟨hc,ht.convex.inter (NI.convex l w),
      hy.pos.trans_le (measureReal_mono hyP hc.measure_lt_top.ne)⟩
  refine ⟨P,hP,OQ.intersect hp ⟨ι,inferInstance,l,w,rfl⟩,hyP,fun i => ?_,
    hausdorffDist_le_of_mem_dist he.le (fun x hx => ⟨x,hyP hx,by simpa using he.le⟩) ?_⟩
  · obtain ⟨x,hx,heq,_⟩ := sup_bound hP (l i)
    obtain ⟨y,hy',heq',_⟩ := sup_bound hy (l i)
    exact le_antisymm (heq.trans_le (hx.2 i)) (heq'.trans_le (sup_mem hP (hyP hy') (l i)))
  intro x hx
  obtain ⟨y,hy',hd⟩ := mem_thickening_iff.mp (hty hx.1)
  exact ⟨y,hy',hd.le⟩

theorem sequence {n : ℕ} {ι : Type} [Finite ι] {Y : Set (Space n)}
    (hy : PR.Solid Y) (l : ι → Dual n) :
    ∃ P : ℕ → Set (Space n), OQ.Near Y P ∧
      ∀ j, PR.Solid (P j) ∧ ON.Polytope (P j) ∧ Y ⊆ P j ∧
        ∀ i, supVal (P j) (l i) = supVal Y (l i) := by
  choose P hp hq ha hv hd using fun j => approximate hy l (OQ.shrink_in j).1
  exact ⟨P,squeeze_zero (fun _ => hausdorffDist_nonneg) hd OQ.shrink_lim,
    fun j => ⟨hp j,hq j,ha j,hv j⟩⟩

end Planar.BEJ
