import LQGeometry
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.MD
open Dimension

variable {n : ℕ} {R : ℝ} {A K S : Set (Space n)}
    {C : ℕ → Set (Space n)}

/-- Every compact subset of the interior is eventually contained, with
a fixed metric margin. A missing point produces a point deeper outside
the approximant, contradicting the Hausdorff bound. -/
theorem margin (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hs : IsCompact S) (hi : S ⊆ interior K) :
    ∃ r>0, ∀ᶠ j in atTop, thickening r S ⊆ C j := by
  obtain ⟨d,hd,he⟩ := hs.exists_thickening_subset_open isOpen_interior hi
  have hr := half_pos hd
  refine ⟨d/2,hr,?_⟩
  filter_upwards [ht.eventually_lt_const hr] with j hj
  intro x hx
  by_contra h
  obtain ⟨y,hy,hy'⟩ := LQ.deeper (hc j).compact (hc j).convex (hc j).nonempty hr h
  obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp hx
  have hm : y ∈ K := by
    apply interior_subset
    apply he
    refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
    exact (dist_triangle y x z).trans_lt (by linarith only [hy,hz'])
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hn
    (hc j).nonempty hk.isBounded (hc j).compact.isBounded
  obtain ⟨p,hp,hp'⟩ := exists_dist_lt_of_hausdorffDist_lt hm hj hf
  exact (not_lt.mpr hy') ((infDist_le_dist_of_mem hp).trans_lt hp')

theorem inside (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hs : IsCompact S) (hi : S ⊆ interior K) :
    ∀ᶠ j in atTop, S ⊆ interior (C j) := by
  obtain ⟨r,hr,h⟩ := margin hk hn hc ht hs hi
  filter_upwards [h] with j hj
  exact (self_subset_thickening hr S).trans (interior_maximal hj isOpen_thickening)

/-- Separation from any closed set disjoint from the compact limit. -/
theorem outside (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hs : IsClosed S) (hd : Disjoint S K) :
    ∀ᶠ j in atTop, Disjoint S (C j) := by
  have hsub : K ⊆ Sᶜ := fun _ hx hy => Set.disjoint_left.mp hd hy hx
  obtain ⟨d,hr,h⟩ := hk.exists_thickening_subset_open hs.isOpen_compl hsub
  filter_upwards [ht.eventually_lt_const hr] with j hj
  rw [Set.disjoint_left]
  intro x hx hx'
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hn
    (hc j).nonempty hk.isBounded (hc j).compact.isBounded
  obtain ⟨y,hy,hy'⟩ := exists_dist_lt_of_hausdorffDist_lt' hx' hj hf
  exact h (mem_thickening_iff.mpr ⟨y,hy,by rwa [dist_comm]⟩) hx

end Planar.MD
