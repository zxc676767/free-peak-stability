import XUHeight

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {r s y z : ℝ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Integrate the two-height lower bounds along any subsequence and
any choice of a free-peak comparison density on that subsequence. -/
theorem sequence (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) {b : ℝ}
    (hbp : 0<b) (hbl : b<QC.best Y F/volume.real Y)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) {g : ℕ → Space (m+2) → ℝ}
    (hg : ∀ j, Law s (g j)) (hm : ∀ j, BL.mean (g j) = Center.mu (m+2) s) :
    0<b * XT.spread (m+2) s/(2*FG.J (m+2) s 0) ∧
    ∀ᶠ j in atTop, (b * XT.spread (m+2) s/(2*FG.J (m+2) s 0))*(l (p j)*d (p j)) ≤
      BL.tv (G (p j)) (g j) := by
  let e := fun j => density (G (p j)) (g j) (l (p j)*d (p j))
  have hδ (j) := mul_pos (hl (p j)) (hd (p j))
  have h₁ := hp.eventually hG
  have hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0) :=
    h₁.mono fun j hj => (density_int hj.1 (hg j) _).integrableOn
  have hn : 0<m+2 := by omega
  have ha : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y :=
    h₁.mono fun j hj => Eventually.of_forall (density_nonneg hj.1 (hδ j) _)
  have h₂ : ∀ r : ℝ, r<QC.best Y F*XT.spread (m+2) s →
      ∀ᶠ j in atTop, r≤∫ y in Ioi 0, e j y := by
    refine XT.sharp hn hs hi ha ?_
    intro y z hy hyz r hr'
    rw [←one_div,←one_div] at hr'
    have h := pair_lower hk hz hf hr hd hd' hl hl' hs hG hy hyz hr'
    filter_upwards [hp.eventually h,h₁] with j hj hgj
    unfold e
    rw [density_ratio hgj.1 (hg j) (hδ j) hy,
      density_ratio hgj.1 (hg j) (hδ j) (hy.trans hyz)]
    exact hj (g j) (hg j) (hm j)
  have hJ := FG.J_pos hs
  have hv := hk.pos
  have hu := XT.spread_pos hn hs
  refine ⟨by positivity,?_⟩
  obtain ⟨c,hc,hc'⟩ := exists_between
    (mul_lt_mul_of_pos_right ((lt_div_iff₀ hv).mp hbl) hu)
  have hlim := (((peak_limit hk hr hl hl' hs hG).comp hp).const_mul c).div_const 2
  have he : b * XT.spread (m+2) s/(2*FG.J (m+2) s 0) <
      c*(1/(volume.real Y*FG.J (m+2) s 0))/2 := by
    rw [show b * XT.spread (m+2) s/(2*FG.J (m+2) s 0) =
      (b*volume.real Y*XT.spread (m+2) s)*(1/(volume.real Y*FG.J (m+2) s 0))/2
      by field_simp; ring]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc (by positivity)) (by norm_num)
  filter_upwards [h₁,h₂ c hc',hlim.eventually_const_lt he] with j hj h₃ h₄
  exact (mul_le_mul_of_nonneg_right h₄.le (hδ j).le).trans
    (density_tv hj.1 (hg j) (hδ j) h₃)

end Planar.XU
