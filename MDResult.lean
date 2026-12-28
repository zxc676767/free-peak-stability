import MDVolume

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.MD
open Dimension

variable {n : ℕ} {R : ℝ} {A K S : Set (Space n)}
    {C : ℕ → Set (Space n)}

/-- Hausdorff compactness of a sequence bounded by a fixed outer ball
whose volumes tend to one. No uniform inner radius is required. -/
theorem compactness (hc : ∀ j, PR.Solid (C j))
    (hb : ∀ j, C j ⊆ closedBall 0 R)
    (hv : Tendsto (fun j => volume.real (C j)) atTop (𝓝 1)) :
    ∃ (q : ℕ → ℕ) (K : Set (Space n)), StrictMono q ∧ PR.Solid K ∧
      K ⊆ closedBall 0 R ∧ volume.real K = 1 ∧
      Tendsto (fun j => hausdorffDist K (C (q j))) atTop (𝓝 0) ∧
      (∀ S, IsCompact S → S ⊆ interior K → ∀ᶠ j in atTop, S ⊆ C (q j)) ∧
      (∀ S, IsCompact S → Disjoint S K → ∀ᶠ j in atTop, Disjoint S (C (q j))) := by
  have hA := isCompact_closedBall (0:Space n) R
  obtain ⟨q,K,hq,hk,hn,hb',ht⟩ := select hA hc hb
  have hc' (j) : PR.Solid ((C ∘ q) j) := hc (q j)
  have hv' : volume.real K = 1 := tendsto_nhds_unique
    (volume_limit hk hn hc' ht hA (fun j => hb (q j))) (hv.comp hq.tendsto_atTop)
  refine ⟨q,K,hq,⟨hk,convex_limit hk hn hc' ht,hv'.symm ▸ zero_lt_one⟩,
    hb',hv',ht,?_,?_⟩
  · intro S hs hi
    exact (inside hk hn hc' ht hs hi).mono fun _ hj => hj.trans interior_subset
  intro S hs hd
  exact outside hk hn hc' ht hs.isClosed hd

end Planar.MD
