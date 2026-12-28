import BAGGauge
import BAHInput
import BAQRefined
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K : Set (Space (m+2))} {J U : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}

theorem Attains.upper {d : ℝ} (h : Attains s P d) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ j in atTop, FP.dist s (P j)/Real.sqrt (V.errorV s (P j))≤d+ε := by
  obtain ⟨Q,hQ,ht⟩ := h
  filter_upwards [hQ,ht.eventually_lt_const (lt_add_of_pos_right d hε)] with j hj hh
  exact le_trans (div_le_div_of_nonneg_right (FP.upper hj.1 hj.2) (Real.sqrt_nonneg _)) hh.le

set_option maxHeartbeats 650000 in
/-- For an arbitrary vanishing positive deficit sequence the same extracted
trace gives the energy budget and the total variation of a true fitted law. -/
theorem sequence (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) :
    ∃ (l : ℕ → ℕ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (p : Space (m+2))
      (S H J : ℕ → Set (Space (m+2))),
      StrictMono l ∧ p∈K ∧ Aligned K S H J (BAH.rate s (P ∘ l)) F ∧
      OW.Budget s u v (P ∘ l) (OR.relaxed K F) ∧
      Attains s (P ∘ l) (factor s u v*IGM.peak s K F p/2) := by
  obtain ⟨i,E,O,W,K,V,hi,he,hK,_,hh⟩ := BAH.near_input hs h hf
  obtain ⟨z,hz⟩ := hK.interior_nonempty
  obtain ⟨g,_,_,hal,_,_,_,l,p,hl,hp,_,_,_,hr⟩ := hh z hz
  have hm := hi.comp hl
  have ha := IK.sub hal hl
  refine ⟨i ∘ l,NJ.center K z,OP.component K z g,p,_,_,_,hm,hp,ha,?_,?_⟩
  · obtain ⟨hn,hm',_⟩ := OR.attain ha
    exact OW.boundary (e:=E ∘ l) (o:=O ∘ l) (w:=W ∘ l) (z:=z) (OW.closure _) hs h
      (hf.comp hm.tendsto_atTop) (fun j => he (l j)) ha hm' hn
  exact gauge (O:=O ∘ l) (W:=W ∘ l) (z:=z) (E:=E ∘ l)
    hs h (hf.comp hm.tendsto_atTop) (fun j => he (l j)) ha hp hr


theorem extraction (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    BAQ.AlignedExtraction m s (factor s u v) := by
  intro G hG
  obtain ⟨l,K,F,p,S,H,J,hl,hp,ha,hb,ht⟩ := sequence hs h hG
  exact ⟨l,K,F,p,S,H,J,_,hl,hp,ha,by rw [factor_sq]; exact hb.1,ht.upper⟩

end Planar.BAG
