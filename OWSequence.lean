import OWBoundary
import OTStrict
import OVNear
import OSSequence
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension JS LU ND OP
variable {m : ℕ} {s u v : ℝ} {F : ℕ → Space (m+2) → ℝ}


theorem closure (n : ℕ) [Nontrivial (Space n)] : Closure n := by
  intro K U V W A B x hk hz hk' hu hv hw _ _ h₁ hU hV hx ha hb hi
  exact OV.near_end hk hz hk' hu hv hw hU hV
    (tendsto_const_nhds.congr (fun j => (h₁ j).symm))
    hx.1 ha hb hi

/- Density-level conclusion. The two outer radius inequalities, the existence
of third sections and their alignment are proved internally. -/
set_option maxHeartbeats 900000 in
theorem sequence (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) :
    ∃ (p : ℕ → ℕ) (e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2))
      (o w : ℕ → Space (m+2)) (K : Set (Space (m+2))) (V₀ : LV.Velocity (m+2)),
      StrictMono p ∧ (∀ j, MeasurePreserving (e j) volume volume) ∧
      PR.Solid K ∧ volume.real K=1 ∧
      let A := fun j => normalized (F (p j)) u (e j) (o j)
      let B := fun j => normalized (F (p j)) v (e j) (o j)
      ∀ z∈interior K, ∃ W : NJ.Edge (m+2), NJ.IsTrace K z V₀ W ∧ Factored K z W ∧
        Aligned (NJ.center K z) (fun j => move (B j) (-w j) z)
          (fun j => move (A j) (w j) z) (fun j => NJ.center (mid (A j) (B j)) z)
          (fun j => Real.sqrt (V.errorV s (F (p j)))) (component K z W) ∧
        OS.Certificate s u v (F ∘ p) (NJ.center K z) (component K z W) ∧
        Budget s u v (F ∘ p) (OR.relaxed (NJ.center K z) (component K z W)) ∧
        (∫ y in Ioi (0:ℝ), full m s u v y)*OR.relaxed (NJ.center K z) (component K z W)<1 := by
  obtain ⟨p,e,o,w,K,V,hp,he,hK,hv,hh⟩ := OS.sequence hs h hf
  refine ⟨p,e,o,w,K,V,hp,he,hK,hv,?_⟩
  intro A B z hz
  obtain ⟨W,hW,hfac,hal,hb⟩ := hh z hz
  obtain ⟨hn,hm,_⟩ := OR.attain hal
  have ht := hf.comp hp.tendsto_atTop
  have H := boundary (o:=o) (w:=w) (z:=z) (closure _) hs h ht he hal hm hn
  exact ⟨W,hW,hfac,hal,hb,H,OT.weaker hs h hn H.1⟩

end Planar.OW
