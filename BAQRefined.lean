import BAQEnvelope

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ JS OR IGH
variable {m : ℕ} {s a b M : ℝ} {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ}
  {x : Space (m+2)} {G : ℕ → Space (m+2) → ℝ}

def AlignedExtraction (m : ℕ) (s a : ℝ) : Prop :=
  ∀ G : ℕ → Space (m+2) → ℝ, Tendsto G atTop (near (m+2) s) →
    ∃ (p : ℕ → ℕ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2))
      (S H J : ℕ → Set (Space (m+2))) (δ : ℕ → ℝ),
      StrictMono p ∧ x∈K ∧ OP.Aligned K S H J δ F ∧
      a^2 * OR.relaxed K F ≤ 1 ∧
      ∀ ε>0, ∀ᶠ j in atTop, FP.dist s (G (p j))/Real.sqrt (V.errorV s (G (p j))) ≤
        a * IGM.peak s K F x/2+ε

theorem AlignedExtraction.extracted (h : AlignedExtraction m s a)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) : Extracted m s a := by
  intro G hg
  obtain ⟨p,K,F,x,S,H,J,δ,hp,hx,hal,he,hh⟩ := h G hg
  exact ⟨p,K,F,x,hp,hx,hal.body,hal.unit,hal.center,IGH.report hal hs,he,hh⟩

theorem AlignedExtraction.maximal (h : AlignedExtraction m s a)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2))
      (S H J : ℕ → Set (Space (m+2))) (δ : ℕ → ℝ),
      x∈K ∧ OP.Aligned K S H J δ F ∧
      0<relaxed K F ∧ a^2*relaxed K F≤1 ∧
      upper m s ≤ a*IGM.peak s K F x/2 ∧ a*IGM.peak s K F x/2 ≤ IGH.model s K F x := by
  obtain ⟨G,hg,hr⟩ := critical hs
  obtain ⟨p,K,F,x,S,H,J,δ,hp,hx,hal,he,hh⟩ := h G hg
  have hbound : upper m s ≤ a*IGM.peak s K F x/2 := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    apply le_of_tendsto (hr.comp hp.tendsto_atTop)
    simpa only [add_sub_cancel] using hh _ (sub_pos.mpr ht)
  have hR := IGH.report hal hs
  refine ⟨K,F,x,S,H,J,δ,hx,hal,?_,he,hbound,model_upper hs hR hal.unit he x⟩
  refine lt_of_le_of_ne (OR.attain hal).1 ?_
  intro h₀
  rw [hR.2.1 h₀.symm x,mul_zero,zero_div] at hbound
  exact not_le_of_gt ((range hs).1.trans_le (range hs).2) hbound

end Planar.BAQ
