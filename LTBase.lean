import JSUpper

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.LT
open Dimension
variable {n : ℕ} {A B C : Set (Space n)}

def Normalize (n : ℕ) : Prop :=
  ∃ r>0, ∃ R>0, ∀ C : Set (Space n), PR.Solid C →
    1≤volume.real C → volume.real C≤2 →
      ∃ e : Space n ≃L[ℝ] Space n, MeasurePreserving e volume volume ∧
        ∃ z : Space n, ball 0 r ⊆ (fun x => z+e x) '' C ∧
          (fun x => z+e x) '' C ⊆ closedBall 0 R

def Compare (n : ℕ) : Prop :=
  ∀ r>0, ∀ R>0, ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
    volume.real A=1 → volume.real B=1 →
      let C := JS.mix A B (1/2)
      1 ≤ volume.real C → volume.real C≤2 →
        ball 0 r ⊆ C → C ⊆ closedBall 0 R →
        ∃ w : Space n, volume.real (C \ ((fun x => w+x) '' A)) ≤
          K*Real.sqrt (volume.real C-1)

end Planar.LT

