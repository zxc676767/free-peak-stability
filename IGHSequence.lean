import IGHReport
import OWSequence
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGH
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}


open JS OP LU OW
variable {u v : ℝ}
theorem sequence (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto G atTop (near (m+2) s)) :
    ∃ (p : ℕ → ℕ) (e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2))
      (o w : ℕ → Space (m+2)) (K : Set (Space (m+2))) (V₀ : LV.Velocity (m+2)),
      StrictMono p ∧ (∀ j, MeasurePreserving (e j) volume volume) ∧
      PR.Solid K ∧ volume.real K=1 ∧
      let A := fun j => normalized (G (p j)) u (e j) (o j)
      let B := fun j => normalized (G (p j)) v (e j) (o j)
      ∀ z∈interior K, ∃ W : NJ.Edge (m+2), NJ.IsTrace K z V₀ W ∧ Factored K z W ∧
        Aligned (NJ.center K z) (fun j => move (B j) (-w j) z)
          (fun j => move (A j) (w j) z) (fun j => NJ.center (OP.mid (A j) (B j)) z)
          (fun j => Real.sqrt (V.errorV s (G (p j)))) (component K z W) ∧
        OS.Certificate s u v (G ∘ p) (NJ.center K z) (component K z W) ∧
        Budget s u v (G ∘ p) (OR.relaxed (NJ.center K z) (component K z W)) ∧
        Report s (NJ.center K z) (component K z W) := by
  obtain ⟨p,e,o,w,K,V,hp,he,hK,hv,hh⟩ := OW.sequence hs h hf
  refine ⟨p,e,o,w,K,V,hp,he,hK,hv,?_⟩
  intro A B z hz
  obtain ⟨W,hW,hfac,hal,hb,hE,_⟩ := hh z hz
  exact ⟨W,hW,hfac,hal,hb,hE,report hal hs⟩
end Planar.IGH