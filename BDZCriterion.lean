import BDZClose
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v b : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}

theorem criterion (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hg : ∀ {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ} {p : Space (m+2)}
      {A B H : ℕ → Set (Space (m+2))} {d : ℕ → ℝ},
      Aligned K A B H d F → p∈K → 0<OR.relaxed K F →
      Tests m s (IGM.peak s K F p) (OR.relaxed K F)) :
    BAQ.upper m s = BDP.C m s ∧ IGH.lower m s = BDP.C m s ∧
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 (BDP.C m s)) := by
  obtain ⟨u,v,h⟩ := roots_exist (by omega) hs
  obtain ⟨P,hP,hb⟩ := BAQ.critical hs
  obtain ⟨l,K,F,p,A,B,H,Q,_,hp,hal,hj,hQ,ht,hr⟩ := BAR.critical_frame hs h hP hb
  obtain ⟨h₀,h₁⟩ := BAQ.range hs
  obtain ⟨he,_,_⟩ := BAR.bounds hs h hal hj hQ ht hr (h₀.trans_le h₁)
  obtain ⟨h₁,h₂,h₃,_⟩ := close hs h hal hj hQ ht hr (hg hal hp he)
  exact ⟨h₁,h₂,h₃⟩

theorem extremal_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B H d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hc : 0<BDP.C m s)
    (hx : Tests m s (IGM.peak s K F p) (OR.relaxed K F)) :
    Best s P (BDP.C m s) ↔
      0<OR.relaxed K F ∧ IGH.model s K F p = BDP.C m s ∧
      Spent m s u v P (OR.relaxed K F) ∧ Tendsto (loss s P Q) atTop (𝓝 0) := by
  constructor
  · intro hr
    obtain ⟨he,h₂,h₃⟩ := BAR.bounds hs h hal hb hQ ht hr hc
    have hm := le_antisymm (model_le hs hal he hx) (h₂.trans h₃)
    exact ⟨he,hm,(BAR.equality hs h hal hb hQ ht he).mp (hm.symm ▸ hr)⟩
  · rintro ⟨he,hm,h'⟩
    rw [←hm]
    exact (BAR.equality hs h hal hb hQ ht he).mpr h'

end Planar.BDZ
