import XUSequence

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {r s y z : ℝ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- The lower coefficient for distance to the entire free-peak family,
with the exact median spread and the limiting reference mass. -/
theorem lower (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) {b : ℝ}
    (hbp : 0<b) (hbl : b<QC.best Y F/volume.real Y)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    ∀ᶠ j in atTop, (b * XT.spread (m+2) s/(2*FG.J (m+2) s 0))*(l j*d j) ≤ FP.dist s (G j) := by
  by_contra hbad
  obtain ⟨p,hp,h₁⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hbad).and_eventually hG)
  have h₂ (j) : ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
      BL.tv (G (p j)) g < (b * XT.spread (m+2) s/(2*FG.J (m+2) s 0))*(l (p j)*d (p j)) := by
    by_contra! hn
    exact (h₁ j).1 (FP.lower (h₁ j).2.1 (by omega) hs hn)
  choose g hg hm he using h₂
  obtain ⟨j,hj⟩ := (sequence hk hz hf hbp hbl hr hd hd' hl hl' hs hG
    hp.tendsto_atTop hg hm).2.exists
  exact (not_lt.mpr hj) (he j)

end Planar.XU
