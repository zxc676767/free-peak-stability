import BEGNecessary
import BEKResult
import BELResult
import BEJResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEZ
open Dimension ND NP NJ OP OQ BL HG JS LU Ref YR BAR BAG
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K X : Set (Space (m+2))} {J U A B : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}

/-- A prescribed marked limit in a common sequence of volume preserving
coordinates. Only the two positive reference heights are required. -/
def LimitShape (s u v : ℝ) (K : Set (Space (m+2))) (p : Space (m+2)) : Prop :=
  ∃ (P : ℕ → Space (m+2) → ℝ) (E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2))
    (O : ℕ → Space (m+2)),
    Tendsto P atTop (near (m+2) s) ∧ Best s P (BDP.C m s) ∧
    (∀ j, MeasurePreserving (E j) volume volume) ∧ Tendsto O atTop (𝓝 p) ∧
    Near K (fun j => normalized (P j) u (E j) (O j)) ∧
    Near K (fun j => normalized (P j) v (E j) (O j))

theorem chart (h : Roots (m+2) s u v) (hP : BEL.Extremal s K p P) :
    LimitShape s u v K p :=
  ⟨P,fun _ => BEL.ident (m+2),fun _ => p,hP.approach,hP.sharp,fun _ =>
    MeasurePreserving.id volume,tendsto_const_nhds,hP.base u h.lo,hP.base v (h.lo.trans h.hi)⟩

theorem classification (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hk : PR.Solid K) (hi : 0∈interior K) (hv : volume.real K=1) :
    LimitShape s u v K p ↔ BEJ.Shape s K p := by
  rw [BEJ.shape_iff]
  constructor
  · rintro ⟨P,E,O,hf,hr,he,ho,ha,hb⟩
    exact BEG.necessary hs h hk hi hf hr he ho ha hb
  intro hS
  obtain ⟨P,hP⟩ := BEL.realize hs hk hv hS
  exact chart h hP

theorem all_heights (hs : 0<1+((m+2:ℕ):ℝ)*s) (hk : PR.Solid K)
    (hi : 0∈interior K) (hv : volume.real K=1) :
    (∃ P, BEL.Extremal s K p P) ↔ BEJ.Shape s K p := by
  obtain ⟨u,v,h⟩ := roots_exist (by omega) hs
  exact ⟨fun ⟨_,hP⟩ => (classification hs h hk hi hv).mp (chart h hP),
    fun hS => BEL.realize hs hk hv (BEJ.shape_iff.mp hS)⟩

theorem sharp (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    let C := sSup (BEJ.rates m s)
    0<C ∧ BAQ.upper m s = C ∧ IGH.lower m s = C ∧
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  dsimp only
  rw [←BEJ.supremum hs]
  exact ⟨BDZ.positive hs,global hs⟩

end Planar.BEZ
