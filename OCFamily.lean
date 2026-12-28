import OCSegment
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

variable {A B C : ℕ → Set (Space 2)} {w : ℕ → Space 2} {δ : ℕ → ℝ}
  {q : ℕ → ℕ} {U : Dual 2 → ℝ}
open ND JS LU LK JGTV
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂}
  {Z : ℕ → Space 2}

open LX
variable {J : Set (Space 2)} {G L : ℝ → ℝ} {a c d : ℝ}

theorem shape (hs : 0<1+2*s) (h : Roots 2 s u v)
    (ht : Limit s u v F m Z w K U) (hq : LB.QData s G L) (ha : Peak G L a)
    (hun : ∀ x, Peak G L x → x=a) (he : Test K P J G L c) (hd : |d|=1)
    (heq : d*response s u v U P = FG.objective G L a) :
    c=a ∧ ∃ x y, x≠y ∧ P=segment ℝ x y ∧
      segment ℝ x y+J=(G a+L (-a)) • K ∧
      ∀ Q, Part K Q → d*response s u v U Q = cross K P Q / G a := by
  obtain ⟨hc,hv,hs'⟩ := (rigidity hs h ht hq ha hun he hd).mp heq
  have hu := (OK.at_peak hs (OK.left hs) hq ha).2.1
  have hm : 0<mixed K P := by rw [he.mass,hc,← hu];exact ha.2.1
  obtain ⟨x,y,hxy,hp⟩ := interval he.left hv hm
  exact ⟨hc,x,y,hxy,hp,by rw [← hp,he.split,hc],by rwa [← hu]⟩

theorem realize (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) :
    ∃ (k : ℕ → ℕ) (m : ℕ → LH.Map₂) (Z w : ℕ → Space 2) (K : Set (Space 2))
      (U : Dual 2 → ℝ) (V₀ : LV.Velocity 2),
      StrictMono k ∧ Limit s u v (F ∘ k) m Z w K U ∧
      (∀ z ∈ interior K, ∃ W : NJ.Edge 2, NJ.IsTrace K z V₀ W ∧
        (∀ᵐ ω ∂NJ.σ 2, U (nu K z ω)=nu K z ω (W ω))) ∧
      ∀ P, LH.Body P → ∀ R : ℝ, 0≤R → LH.Summand K P R →
        |response s u v U P| ≤ LH.length K P := by
  obtain ⟨R,D,N,e,z,_,_,hg,w',q,V₀,K',U',hq,hK,_,hv,hd,hu,ht,_,hw⟩ :=
    OA.planar hs h hf
  let k (i) := q i+N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right (hq h) _
  have hl : Limit s u v (F ∘ k) (e ∘ q) (z ∘ q) (w' ∘ q) K' U' :=
    ⟨hf.comp hk.tendsto_atTop,fun i => (hg (q i)).1,fun i => (hg (q i)).2.1,
      fun i => (hg (q i)).2.2.1,fun i => Real.sqrt_pos.mpr (hg (q i)).2.2.2.2.2.2.2.1,
      hK,hv,hd,hu,ht⟩
  exact ⟨k,_,_,_,_,_,V₀,hk,hl,hw,fun _ hp _ hr => bound hs h hl hp hr⟩

end Planar.OC
