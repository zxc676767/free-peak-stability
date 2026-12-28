import LOSymmetric
import LNBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LO
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ}
  {x y z p q : Space n} {a b t : ℝ}
variable {u v : Space n} {X Y : Space n → Space n}


theorem transport (ha : PR.Solid A) (h : LN.Potential A B f g) :
    ∃ X Y : Space n → Space n, (∀ x, X x ∈ A) ∧
      LipschitzWith 2 X ∧ LipschitzWith 2 Y ∧ (∀ x, X x+Y x = (2:ℕ) • x) ∧
      (∀ x, DifferentiableAt ℝ X x → ∀ u v, ⟪fderiv ℝ X x u, v⟫ = ⟪u, fderiv ℝ X x v⟫) ∧
      ∀ S ⊆ JS.mix A B (1/2), MeasurableSet S →
      (1:ℝ≥0∞) ≤ volume (X '' S)+volume (Y '' (JS.mix A B (1/2) \ S)) := by
  obtain ⟨X,Y,hp⟩ := graph_exists ha.compact ha.nonempty h.convex h.first
  have hh (x) : X x+Y x = (2:ℕ) • x := by rw [hp.eq,two_smul,two_smul]
  refine ⟨X,Y,fun p => (hp.supp p).1,hp.lip.1,hp.lip.2,hh,hp.symmetric,?_⟩
  intro S _ _
  refine h.image_le hp.eq ?_ S
  intro x hx y hy hxy
  exact (hp.supp _).unique (u:=x) (v:=y) ⟨hx,h.support hx hy hxy⟩
    (by rw [hp.eq,smul_smul];norm_num)

end Planar.LO
