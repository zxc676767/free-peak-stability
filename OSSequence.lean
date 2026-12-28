import OPCoefficient
import ORFinal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OS
open Dimension JS LU ND OP
variable {m : ℕ} {s u v : ℝ} {F : ℕ → Space (m+2) → ℝ}

def Certificate (s u v : ℝ) (F : ℕ → Space (m+2) → ℝ)
    (K : Set (Space (m+2))) (g : NJ.Dir (m+2) → ℝ) :=
  let E := OR.relaxed K g
  let I := ∫ y in Ioi (0:ℝ), full m s u v y
  0≤E ∧ I*E≤1 ∧
  Tendsto (fun j => residualMagnitude s u v (F j) E) atTop (𝓝 (1-I*E)) ∧
  (I*E=1 ↔
    (Tendsto (fun j => ∫ y in Ioi (0:ℝ), |bills s u v (F j) y-full m s u v y*E|)
      atTop (𝓝 0) ∧ Tendsto (fun j => offsetCost s u v (F j)) atTop (𝓝 0))) ∧
  ∀ η : ℕ → ℝ, (∀ j, 0<η j) → Tendsto η atTop (𝓝 0) →
    ∃ A B : ℕ → Set (Space (m+2)),
      Aligned K A B (OR.halfway A B) (fun j => η j/2) g ∧
      (∀ j, ON.Polytope (A j) ∧ ON.Polytope (B j)) ∧
      ∀ t∈Ioo (0:ℝ) 1,
        Tendsto (fun j => OQ.error 2 (ON.segment (A j) (B j) t) (A j) (B j) 0 (η j) g)
          atTop (𝓝 0) ∧
        Tendsto (fun j => ON.excess (A j) (B j) (η j) t)
          atTop (𝓝 (OR.factor m t*E))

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
        Certificate s u v (F ∘ p) (NJ.center K z) (component K z W) := by
  obtain ⟨p,e,o,w,K,V,hp,he,hK,hv,hh⟩ := density_global hs h hf
  refine ⟨p,e,o,w,K,V,hp,he,hK,hv,?_⟩
  intro A B z hz
  obtain ⟨W,hW,hfac,hal,hb⟩ := hh z hz
  obtain ⟨hn,hm,_⟩ := OR.attain hal
  have hi := (OQ.finite_iff hal.body (OQ.good_two hal.square)).mpr hm
  have ht := hf.comp hp.tendsto_atTop
  refine ⟨W,hW,hfac,hal,hn,(hb _ hn hi).2,?_,?_,?_⟩
  · exact remainder hs h ht he (o:=o) (w:=w) (z:=z) hal hi hn
  · exact saturated_iff hs h ht he (o:=o) (w:=w) (z:=z) hal hi hn
  intro η hd h₀
  exact (OR.aligned_matching hal hd h₀).2.2

end Planar.OS
