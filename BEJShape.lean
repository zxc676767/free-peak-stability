import BEJSample
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEJ
open Dimension ND NI NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r ε : ℝ} {F : Dir (m+2) → ℝ}

def Shape (s : ℝ) (K : Set (Space (m+2))) (p : Space (m+2)) : Prop :=
  ∃ (X Y : ℕ → Set (Space (m+2))) (z : ℕ → Space (m+2)) (r : ℕ → ℝ),
    OQ.Near K X ∧ Tendsto z atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 (BDP.C m s)) ∧
    ∀ j, Sample s (X j) (Y j) (z j) (r j)

/-- Simultaneous approximation on an arbitrary sequence of genuine
samples. The base and marked point are fixed separately at every index. -/
theorem replace_tests {X Y : ℕ → Set (Space (m+2))} {z : ℕ → Space (m+2)}
    {r : ℕ → ℝ} (h : ∀ j, BEY.Sample s (X j) (Y j) (z j) (r j))
    (hr : Tendsto r atTop (𝓝 I)) :
    ∃ (W : ℕ → Set (Space (m+2))) (u : ℕ → ℝ),
      Tendsto (fun j => hausdorffDist (Y j) (W j)) atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 I) ∧
      ∀ j, Y j ⊆ W j ∧ Sample s (X j) (W j) (z j) (u j) := by
  choose W u hh hs hd hu using fun j => close (h j) (OQ.shrink_in j).1
  refine ⟨W,u,squeeze_zero (fun _ => hausdorffDist_nonneg)
    (fun j => (hd j).le) OQ.shrink_lim,?_,fun j => ⟨hs j,hh j⟩⟩
  rw [tendsto_iff_dist_tendsto_zero] at hr ⊢
  have ht := OQ.shrink_lim.add hr
  rw [zero_add] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun j =>
    (dist_triangle (u j) (r j) I).trans (add_le_add (hu j).le le_rfl)) ht

theorem shape_iff : Shape s K p ↔ BEY.Shape s K p := by
  constructor
  · rintro ⟨X,Y,z,r,hK,hp,hr,h⟩
    exact ⟨X,Y,z,r,hK,hp,hr,fun j => (h j).1⟩
  rintro ⟨X,Y,z,r,hK,hp,hr,h⟩
  obtain ⟨W,u,_,hu,hh⟩ := replace_tests h hr
  exact ⟨X,W,z,u,hK,hp,hu,fun j => (hh j).2⟩

theorem extremal (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : 0<BDP.C m s)
    (he : 0<OR.relaxed K F) (hv : volume.real K=1)
    (hmodel : IGH.model s K F p = BDP.C m s)
    (ht : BEY.Tests s (IGM.peak s K F p) (OR.relaxed K F) K p) :
    Shape s K p :=
  shape_iff.mpr (BEY.extremal hs hc he hv hmodel ht)

end Planar.BEJ
