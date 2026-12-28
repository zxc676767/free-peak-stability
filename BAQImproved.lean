import BAQPremium

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ JS OR IGH
variable {m : ℕ} {s a b M : ℝ} {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ}
  {x : Space (m+2)} {G : ℕ → Space (m+2) → ℝ}

variable {S H J : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

theorem model_refined (h : OP.Aligned K S H J δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (x : Space (m+2)) :
    IGH.model s K F x ≤ IGH.base s K F * BAQ.factor (m+2) s := by
  obtain ⟨_,_,_,hm⟩ := IGH.motion h hs
  have hp := peak_bound (by omega) hs hm x
  unfold IGH.model IGH.base
  have hv : 0≤2*volume.real K := by rw [h.unit];norm_num
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hp hv)
    (Real.sqrt_nonneg _)).trans_eq ?_
  ring

theorem AlignedExtraction.improved (h : AlignedExtraction m s a)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    upper m s ≤ IGH.lower m s * BAQ.factor (m+2) s := by
  obtain ⟨K,F,x,S,H,J,δ,_,hal,hE,_,h₁,h₂⟩ := h.maximal hs
  have hb := ((IGH.report hal hs).2.2 hE).1.2
  have hp := zero_lt_one.trans (factor_gt_one (by omega) hs)
  exact (h₁.trans h₂).trans ((model_refined hal hs x).trans (mul_le_mul_of_nonneg_right hb hp.le))

/-- The optimal scalar multiplier is strictly smaller than the quotient
of the maximum starred price and the median ordinary price. -/
theorem AlignedExtraction.refined (h : AlignedExtraction m s a)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    (1 ≤ upper m s / lower m s ∧ upper m s / lower m s ≤ BAQ.factor (m+2) s) ∧
    1 < BAQ.factor (m+2) s ∧
    ∃ z∈Ioo (-1:ℝ) 0, ICZ.aStar (m+2) s z=YH.q (m+2) s ∧
      (∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar (m+2) s c ≤ ICZ.priceStar (m+2) s z) ∧
      BAQ.factor (m+2) s < ICZ.priceStar (m+2) s z / YH.price (m+2) s 0 := by
  obtain ⟨z,hz,he,hM,hu,_⟩ := (h.extracted hs).ratio hs
  exact ⟨⟨hu,(div_le_iff₀' (range hs).1).mpr (h.improved hs)⟩,factor_gt_one (by omega) hs,
    z,hz,he,hM,factor_lt (by omega) hs hM⟩

end Planar.BAQ
