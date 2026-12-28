import BDZCriterion
import BDZPositive
import BDNResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v b : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}

theorem extraction (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) :
    ∃ (l : ℕ → ℕ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (p : Space (m+2))
      (S H J X Y Z : ℕ → Set (Space (m+2))),
      StrictMono l ∧ p∈K ∧ Aligned K S H J (BAH.rate s (P ∘ l)) F ∧
      OW.Budget s u v (P ∘ l) (OR.relaxed K F) ∧
      BDN.Marked K p 2 F (OR.relaxed K F) X Y Z ∧
      Attains s (P ∘ l) (factor s u v*IGM.peak s K F p/2) := by
  obtain ⟨l,K,F,p,S,H,J,hl,hp,ha,hb,ht⟩ := BAG.sequence hs h hf
  obtain ⟨X,Y,Z,hm⟩ := BDN.aligned ha hp
  exact ⟨l,K,F,p,S,H,J,X,Y,Z,hl,hp,ha,hb,hm,ht⟩

theorem reduction (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hg : ∀ {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ} {p : Space (m+2)}
      {A B H : ℕ → Set (Space (m+2))} {d : ℕ → ℝ},
      Aligned K A B H d F → p∈K → 0<OR.relaxed K F →
      ∀ {X Y Z}, BDN.Marked K p 2 F (OR.relaxed K F) X Y Z →
      Tests m s (IGM.peak s K F p) (OR.relaxed K F)) :
    BAQ.upper m s = BDP.C m s ∧ IGH.lower m s = BDP.C m s ∧
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 (BDP.C m s)) := by
  obtain ⟨u,v,h⟩ := roots_exist (by omega) hs
  obtain ⟨P,hP,hb⟩ := BAQ.critical hs
  obtain ⟨l,K,F,p,A,B,H,Q,_,hp,hal,hj,hQ,ht,hr⟩ := BAR.critical_frame hs h hP hb
  obtain ⟨h₀,h₁⟩ := BAQ.range hs
  obtain ⟨he,_,_⟩ := BAR.bounds hs h hal hj hQ ht hr (h₀.trans_le h₁)
  obtain ⟨X,Y,Z,hm⟩ := BDN.aligned hal hp
  obtain ⟨h₁,h₂,h₃,_⟩ := close hs h hal hj hQ ht hr (hg hal hp he hm)
  exact ⟨h₁,h₂,h₃⟩


end Planar.BDZ
