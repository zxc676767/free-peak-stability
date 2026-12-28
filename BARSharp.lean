import BARResult
import BAQSaturation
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

/-- Necessary and sufficient conditions for equality in the global ratio
bound, in a frame extracted from a sequence realizing the upper limit. -/
theorem maximal_eq (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B J d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hr : Best s P (BAQ.upper m s)) :
    BAQ.upper m s=IGH.lower m s * BAQ.factor (m+2) s ↔
      IGH.base s K F=IGH.lower m s ∧
      IGM.peak s K F p=YJ.joint s K F * BAQ.factor (m+2) s ∧
      BAQ.AngularEquality s K F p ∧
      Spent m s u v P (OR.relaxed K F) ∧ Tendsto (loss s P Q) atTop (𝓝 0) := by
  have hv := BAQ.range hs
  obtain ⟨he,h₁,_⟩ := bounds hs h hal hb hQ ht hr (hv.1.trans_le hv.2)
  have hf : factor s u v^2*OR.relaxed K F≤1 := by rw [factor_sq]; exact hb.1
  constructor
  · intro hx
    obtain ⟨_,_,ha,hm,hc,hd⟩ := BAQ.saturation hs hal he hf h₁ hx
    exact ⟨ha,hc,hd,(equality hs h hal hb hQ ht he).mp (hm.symm ▸ hr)⟩
  rintro ⟨ha,hc,_,hx⟩
  have hj := (equality hs h hal hb hQ ht he).mpr hx
  rw [tendsto_nhds_unique hr hj,←ha,IGH.model,IGH.base,hc]
  ring

theorem gap_shape (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B J d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hp : p∈K) (hr : Best s P (BAQ.upper m s)) (hg : IGH.lower m s<BAQ.upper m s) :
    p∈frontier K ∧ ¬ StrictConvex ℝ K ∧ 0<σ (m+2) (ICW.contact K p) ∧
    ¬ Clear s K F p := by
  have hv := BAQ.range hs
  obtain ⟨he,h₁,h₂⟩ := bounds hs h hal hb hQ ht hr (hv.1.trans_le hv.2)
  have hc : ¬ Clear s K F p := fun hc =>
    not_le_of_gt hg ((h₁.trans h₂).trans (((IGH.report hal hs).2.2 he).2.2.1 p hc))
  have hn := mt (clear_of_shape hs hal hp) hc
  exact ⟨⟨subset_closure hp,fun hi => hn (.inl hi)⟩,fun hh => hn (.inr (.inl hh)),
    pos_iff_ne_zero.mpr (fun hh => hn (.inr (.inr hh))),hc⟩

end Planar.BAR
