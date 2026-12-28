import BBFBase
import BATLower
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT BAT BBF NP
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {l : Dual (n+1)} {b : ℕ → ℝ} {β u C : ℝ} {ι : Type*} [Fintype ι] {V : ι → Set (Space (n+1))} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}


theorem translate (A W : Set (Space (n+1))) (q : Space (n+1)) :
    volume.real (((fun y => q+y) '' A)∩W) = volume.real (A∩NJ.center W q) := by
  rw [← OP.center_vol _ q]
  congr 1
  ext y
  simp [NJ.center]

theorem recenter (K P : Set (Space (n+1))) (u d β : ℝ) (x q : Space (n+1)) :
    NJ.center (pull K P u d (u+d*β) x) q =
      pull (NJ.center K q) P u d (u+d*β) (x+β • q) := by
  ext y
  constructor
  · rintro ⟨_,⟨k,hk,rfl⟩,_,⟨p,hp,rfl⟩,he⟩
    refine ⟨_,⟨k-q,show q+(k-q)∈K by simpa using hk,rfl⟩,_,⟨p,hp,rfl⟩,?_⟩
    change u • k+d • p=(u+d*β) • (q+y)+d • x at he
    linear_combination (norm := module) he
  · rintro ⟨_,⟨k,hk,rfl⟩,_,⟨p,hp,rfl⟩,he⟩
    refine ⟨_,⟨q+k,hk,rfl⟩,_,⟨p,hp,rfl⟩,?_⟩
    change u • k+d • p=(u+d*β) • y+d • (x+β • q) at he
    linear_combination (norm := module) he

theorem half (w : Patch K l) (x) (hx : x∈NJ.center K w.q) : (w.e x).1≤0 := by
  have hh := w.hsup (w.q+x) hx
  rw [map_add] at hh
  rw [w.he]
  linarith

end Planar.BBW
