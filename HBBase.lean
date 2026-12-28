import FGExpansion

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

def box (m : ℕ) (c t : ℝ) : Set (Space (m+1)) :=
  {x | ∀ i : Fin (m+1), x i ∈ Icc (0:ℝ) (if i=0 then t+c else t)}

def side (m : ℕ) (c t : ℝ) (i : Fin (m+1)) := if i = 0 then t+c else t

theorem mem_box : x ∈ box m c t ↔ ∀ i, x i ∈ Icc (0:ℝ) (side m c t i) := Iff.rfl

theorem side_nn (hc : 0 ≤ c) (ht : 0 ≤ t) (i : Fin (m+1)) : 0 ≤ side m c t i := by
  unfold side
  split <;> positivity

theorem zero_mem_box (m : ℕ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (0 : Space (m+1)) ∈ box m c t :=
  fun i => ⟨le_rfl,side_nn hc ht i⟩

end Planar.HB
