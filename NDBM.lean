import NDStep

/-! Brunn–Minkowski for compact convex sets of positive volume in all
positive Euclidean dimensions. The proof is by induction on dimension,
using the distribution of the volumes of parallel sections. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension

theorem all_dimensions {n : ℕ} (hn : 0 < n) : Bound n (Space n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨e,he⟩ := coordinates (E:=ℝ) (F:=Space 1) (by simp [Space]) (by simp [Space])
    exact pull e he base
  | succ n hn ih =>
    letI : (volume : Measure (Split n)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Space n))
    obtain ⟨e,he⟩ := coordinates (E:=Split n) (F:=Space (n+1))
      (by simp [Split,Space,Module.finrank_prod,Nat.add_comm]) (by simp [Space])
    intro A B C ha
    exact pull (n:=n+1) e he (step hn ih) (B:=B) (C:=C) ha

theorem bm {n : ℕ} (hn : 0 < n) {A B C : Set (Dimension.Space n)}
    (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (pa : 0 < volume.real A) (pb : 0 < volume.real B)
    {a b : ℝ} (ea : 0 ≤ a) (eb : 0 ≤ b) (e : a+b=1)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    a * (volume.real A)^(1/(n:ℝ)) + b * (volume.real B)^(1/(n:ℝ)) ≤
      (volume.real C)^(1/(n:ℝ)) :=
  all_dimensions hn ha hb hc va vb vc pa pb ea eb e hm

end Planar.ND