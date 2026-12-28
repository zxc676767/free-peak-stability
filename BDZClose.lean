import BDZModel
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v b : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}

theorem model_le (hs : 0<1+((m+2:ℕ):ℝ)*s) (hal : Aligned K A B H d F)
    (he : 0<OR.relaxed K F)
    (ht : Tests m s (IGM.peak s K F p) (OR.relaxed K F)) :
    IGH.model s K F p ≤ BDP.C m s := by
  rw [IGH.model,hal.unit,mul_one,div_le_iff₀ (Real.sqrt_pos.mpr he)]
  linarith only [price hs ht]

/-- It suffices to construct tests on one frame obtained from a sequence
realizing the upper limit. Their existence is a separate geometric problem. -/
theorem close (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B H d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hr : Best s P (BAQ.upper m s))
    (hx : Tests m s (IGM.peak s K F p) (OR.relaxed K F)) :
    BAQ.upper m s = BDP.C m s ∧ IGH.lower m s = BDP.C m s ∧
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 (BDP.C m s)) ∧
    IGH.model s K F p = BDP.C m s ∧ Spent m s u v P (OR.relaxed K F) ∧
    Tendsto (loss s P Q) atTop (𝓝 0) := by
  obtain ⟨h₀,h₁⟩ := BAQ.range hs
  obtain ⟨he,h₂,h₃⟩ := BAR.bounds hs h hal hb hQ ht hr (h₀.trans_le h₁)
  have hu := h₂.trans h₃
  have hv := model_le hs hal he hx
  have hl := BDP.le_lower hs
  have hc := hu.trans (hv.trans hl)
  have hC := le_antisymm (h₁.trans (hu.trans hv)) hl
  have hm := le_antisymm hu (hv.trans (hl.trans h₁))
  refine ⟨le_antisymm (hu.trans hv) (hl.trans h₁),hC,?_,
    le_antisymm hv (hl.trans (h₁.trans hu)),?_⟩
  · rw [←hC]
    exact BAQ.convergence hs hc
  exact (BAR.equality hs h hal hb hQ ht he).mp (hm ▸ hr)

end Planar.BDZ
