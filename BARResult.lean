import BARBalance
import BAQImproved
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAR
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K : Set (Space (m+2))} {J U : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}
open BAG IGH
variable {A B : ℕ → Set (Space (m+2))} {d : ℕ → ℝ} {r C : ℝ}

theorem global_ratio (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    (1 ≤ BAQ.upper m s / IGH.lower m s ∧ BAQ.upper m s / IGH.lower m s ≤ BAQ.factor (m+2) s) ∧
    1 < BAQ.factor (m+2) s ∧
    ∃ z∈Ioo (-1:ℝ) 0, ICZ.aStar (m+2) s z=YH.q (m+2) s ∧
      (∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar (m+2) s c ≤ ICZ.priceStar (m+2) s z) ∧
      BAQ.factor (m+2) s < ICZ.priceStar (m+2) s z / YH.price (m+2) s 0 := by
  obtain ⟨u,v,h⟩ := roots_exist (by omega) hs
  exact (BAG.extraction hs h).refined hs

theorem critical_frame (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) (hr : Best s P (BAQ.upper m s)) :
    ∃ (l : ℕ → ℕ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (p : Space (m+2))
      (A B J : ℕ → Set (Space (m+2))) (Q : ℕ → Space (m+2) → ℝ),
      StrictMono l ∧ p∈K ∧ Aligned K A B J (BAH.rate s (P ∘ l)) F ∧
      OW.Budget s u v (P ∘ l) (OR.relaxed K F) ∧
      (∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s) ∧
      Tendsto (fun j => BL.tv (P (l j)) (Q j)/BAH.rate s (P ∘ l) j) atTop
        (𝓝 (factor s u v*IGM.peak s K F p/2)) ∧
      Best s (P ∘ l) (BAQ.upper m s) := by
  obtain ⟨l,K,F,p,A,B,J,hl,hp,ha,hb,Q,hQ,ht⟩ := BAG.sequence hs h hf
  exact ⟨l,K,F,p,A,B,J,Q,hl,hp,ha,hb,hQ,ht,Tendsto.comp hr hl.tendsto_atTop⟩

theorem clear_of_shape (hs : 0<1+((m+2:ℕ):ℝ)*s) (hal : Aligned K A B J d F)
    (hp : p∈K) (h : p∈interior K ∨ StrictConvex ℝ K ∨ σ (m+2) (ICW.contact K p)=0) :
    Clear s K F p := by
  obtain ⟨_,_,_,hm⟩ := IGH.motion hal hs
  obtain ⟨b,x,hx⟩ := YJ.attained hm hs
  rcases h with h|h|h
  · exact ⟨b,x,hx,by simp [ICW.contact_interior h]⟩
  · exact (IGM.premium hm (by omega) hs p).2.mp
      (IGM.strict_convex hm (by omega) hs hp h)
  exact ⟨b,x,hx,by simp [Measure.restrict_eq_zero.mpr h]⟩

theorem clear_limit (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B J d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hr : Best s P (BAQ.upper m s)) (hc : Clear s K F p) :
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 (IGH.lower m s)) ∧
    IGH.base s K F=IGH.lower m s ∧ Spent m s u v P (OR.relaxed K F) ∧
    Tendsto (loss s P Q) atTop (𝓝 0) := by
  have hv := BAQ.range hs
  obtain ⟨he,h₁,h₂⟩ := bounds hs h hal hb hQ ht hr (hv.1.trans_le hv.2)
  obtain ⟨hg,h₀,hh,_⟩ := (IGH.report hal hs).2.2 he
  have hx := hh p hc
  have ht' := h₁.trans h₂
  have he' := le_antisymm ht' (hx.trans hv.2)
  have hc' := (h₀ p).mpr hc
  refine ⟨BAQ.convergence hs (ht'.trans hx),le_antisymm hg.2
    (hv.2.trans (ht'.trans_eq hc')),?_⟩
  exact (equality hs h hal hb hQ ht he).mp (he' ▸ hr)

end Planar.BAR
