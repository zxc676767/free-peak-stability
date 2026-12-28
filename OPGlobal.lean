import OPJoint
import OPWholeMeasure
import OPAll
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


theorem full_finite
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.FiniteTest K 0 2 g E) (hE' : 0≤E) :
    IntegrableOn (fun y => full m s u v y*E) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), full m s u v y)*E≤1 := by
  have hm := (OQ.finite_iff hal.body (OQ.good_two hal.square)).mp hE
  exact full_integrated hs h hf hE' (fun _ hy => all_bills hs h hf he hal hm hy)

def fullTests (m : ℕ) (s u v : ℝ) (K : Set (Space (m+2))) (z : Space (m+2))
    (W : NJ.Edge (m+2)) :=
  ∀ E≥0, OQ.FiniteTest (NJ.center K z) 0 2 (component K z W) E →
    IntegrableOn (fun y => full m s u v y*E) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), full m s u v y)*E≤1

set_option maxHeartbeats 900000 in
/-- Simultaneous boundary factorization, strong support convergence, and
the global contribution from the three intervals of the variance integral. -/
theorem density_global (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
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
          (fun j => Real.sqrt (V.errorV s (F (p j)))) (component K z W) ∧ fullTests m s u v K z W := by
  obtain ⟨R,D,N,e,o,hR,hD,hg,X,Y,w,p,V₀,T,K,hx,hp,hv,hT,hsym,hK,hb,hk,hd,ho₁,ho₂,hw,
    _,_,_,_,_,_,hc⟩ := LU.aligned_compactness (by omega) hs h hf
  let l := fun j => p j+N
  have hl : StrictMono l := fun _ _ hi => Nat.add_lt_add_right (hp hi) N
  have he (j) := (hg (p j)).1
  refine ⟨l,e ∘ p,o ∘ p,w ∘ p,K,V₀,hl,he,hK,hk,?_⟩
  intro A B z hz
  obtain ⟨W,hW,hfac,hal,_⟩ := hc z hz
  refine ⟨W,hW,hfac,hal,?_⟩
  intro E hE' hE
  exact full_finite (o:=o ∘ p) (w:=w ∘ p) (z:=z) (e:=e ∘ p) hs h
    (hf.comp hl.tendsto_atTop) he hal hE hE'

end Planar.OP
