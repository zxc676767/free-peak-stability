import XUThreshold
import XUFit
import XURaw

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {r s y z : ℝ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- For each fixed pair of heights, the strict lower bound holds
simultaneously for all comparison densities at the input's thresholds.
The right hand side uses the original symmetric differences. -/
theorem pair_lower (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2)))
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B))
    (hy : 0<y) (hyz : y<z) (hr' : r<QC.best Y F*(1/T s y-1/T s z)) :
    ∀ᶠ j in atTop, ∀ g : Space (m+2) → ℝ, Law s g → BL.mean g = Center.mu (m+2) s →
      r ≤ delta (level (G j) y) (HI.slice g (M (G j)) y) / ((l j*d j)*(T s y)^(m+2)) +
        delta (level (G j) z) (HI.slice g (M (G j)) z) / ((l j*d j)*(T s z)^(m+2)) := by
  by_contra hbad
  obtain ⟨p,hp,h₁⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hbad).and_eventually hG)
  have h := pair_limit (G:=G) hk hz hf hr hd hd' hl hl' hp.tendsto_atTop
    (fun j => (h₁ j).2.2) hy hyz
  have hh := thresholds (l:=l ∘ p) (d:=d ∘ p)
    (fun _ => hl _) (hl'.comp hp.tendsto_atTop)
    (fun _ => hd _) (hd'.comp hp.tendsto_atTop) h hy hyz hr'
  obtain ⟨j,h₁j,h₂j,h₃j,h₄j⟩ := hh.exists
  apply (h₁ j).1
  intro g hg hm
  have hδ := mul_pos (hl (p j)) (hd (p j))
  have hu := T_pos s hy
  have hv := T_pos s (hy.trans hyz)
  have h₂ := hl (p j)
  have h₃ := free_price h.pos hs (h₁ j).2.1 (h.left j) (h.right j) (h.scale j)
    (inv_pos.mpr (add_pos hu (by positivity : 0<2*l (p j))))
    (inv_pos.mpr (add_pos hv (by positivity : 0<2*l (p j))))
    h₁j h₂j h₃j h₄j y z hg hm
  have h₄ := (le_div_iff₀ hδ).mpr h₃
  rw [add_div] at h₄
  exact h₄.trans (add_le_add (raw _ _ hu h₂ hδ) (raw _ _ hv h₂ hδ))

end Planar.XU
