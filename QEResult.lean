import QEAxis
import QEProbe
import PCCharts
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QE
open PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ OX
variable {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l a₀ b₀ : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m}
  {F : Dir (m+2) → ℝ}

theorem lower (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) {b : ℝ}
    (hbp : 0<b) (hbl : b<QC.best Y F/(volRadius Y)^(m+2))
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    ∀ᶠ j in atTop, probe (m+2) s * (b*PC.window s)*(l j*d j) ≤ FP.dist s (G j) := by
  by_contra hn
  have hh : ∃ᶠ j in atTop, l j<1 ∧ (∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) ∧
      ∃ z, ∃ a∈Ioo (1:ℝ) 2, ∃ u∈Ioo (3:ℝ) 4,
        delta (chart (level (G j) a) z) (chart (level (G j) u) z)<b*PC.window s*(l j*d j) := by
    refine ((not_eventually.mp hn).and_eventually
      (hG.and (hl'.eventually_lt_const zero_lt_one))).mono ?_
    rintro i ⟨hbad,⟨hg,ht⟩,hi⟩
    refine ⟨hi,ht,?_⟩
    by_contra! hc
    apply hbad
    rw [mul_assoc]
    exact probe_lower (by omega) hs hg (mul_pos (mul_pos hbp (window_pos s))
      (mul_pos (hl i) (hd i))) hc
  obtain ⟨p,hp,h₁⟩ := extraction_of_frequently_atTop hh
  choose z a ha u hu hc using fun j => (h₁ j).2.2
  have hr' := axis_bound (G:=G) hk hz hf hbp hbl hr hd hd' hl hl' hp.tendsto_atTop
    (fun j => (h₁ j).1) (fun j => (h₁ j).2.1) ha hu z
  obtain ⟨j,hj⟩ := hr'.exists
  exact lt_asymm hj (hc j)
end Planar.QE
