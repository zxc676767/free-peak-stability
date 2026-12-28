import ZTBound

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Trial upper bound, for every fixed translation velocity. -/
theorem upper (hk : PR.Solid Y) (_hz : 0∈interior Y)
    (_hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (_hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hlittle : Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ y>0, IsCompact (H j y))
    (hm : ∀ᶠ j in atTop, AEStronglyMeasurable
      (fun y => Real.exp (-y)*delta (level (G j) y) (H j y)) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun y => Real.exp (-y)*(volume.real (level (G j) y)-volume.real (H j y)))
        (volume.restrict (Ioi 0)))
    (hlim : ∀ y>0, Tendsto (fun j => delta (level (G j) y) (H j y)/(l j*d j))
      atTop (𝓝 (T s y^(m+2) * |(T s y)⁻¹-(T s (XT.cut (m+2) s))⁻¹| * QC.cost Y F 0 x)))
    (hsign : ∀ y>0, Tendsto (fun j => (volume.real (level (G j) y)-volume.real (H j y))/(l j*d j))
      atTop (𝓝 0))
    (hbound : ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y) (H j y)/(l j*d j) ≤ C'*(1+T s y^(m+2)))
    (htv : ∀ᶠ j in atTop, ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
      2*BL.tv (G j) g ≤ M (G j)*(
        (∫ y in Ioi 0, Real.exp (-y)*delta (level (G j) y) (H j y)) +
        |(∫ y in Ioi 0, Real.exp (-y)*(volume.real (level (G j) y)-volume.real (H j y)))| +
        2*C*(l j)^(m+3))) :
    ∀ r : ℝ, QC.cost Y F 0 x * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)) < r →
      ∀ᶠ j in atTop, FP.dist s (G j)/(l j*d j)<r := by
  obtain ⟨q,hq,hq'⟩ := bound hk hr hd hl hl' hs hG hlittle hc hm hlim hsign hbound htv
  intro r hr'
  filter_upwards [hq,hq'.eventually_lt_const hr'] with j hj hj'
  exact (div_le_div_of_nonneg_right hj (mul_pos (hl j) (hd j)).le).trans_lt hj'

/-- If the best affine approximation can be chosen with zero scalar part,
    the trial bound meets the free-peak lower coefficient. The full loss
    profiles of a sequence of comparison laws then converge in L¹. -/
theorem matched (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hlittle : Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ y>0, IsCompact (H j y))
    (hm : ∀ᶠ j in atTop, AEStronglyMeasurable
      (fun y => Real.exp (-y)*delta (level (G j) y) (H j y)) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun y => Real.exp (-y)*(volume.real (level (G j) y)-volume.real (H j y)))
        (volume.restrict (Ioi 0)))
    (hlim : ∀ y>0, Tendsto (fun j => delta (level (G j) y) (H j y)/(l j*d j))
      atTop (𝓝 (T s y^(m+2) * |(T s y)⁻¹-(T s (XT.cut (m+2) s))⁻¹| * QC.cost Y F 0 x)))
    (hsign : ∀ y>0, Tendsto (fun j => (volume.real (level (G j) y)-volume.real (H j y))/(l j*d j))
      atTop (𝓝 0))
    (hbound : ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y) (H j y)/(l j*d j) ≤ C'*(1+T s y^(m+2)))
    (htv : ∀ᶠ j in atTop, ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
      2*BL.tv (G j) g ≤ M (G j)*(
        (∫ y in Ioi 0, Real.exp (-y)*delta (level (G j) y) (H j y)) +
        |(∫ y in Ioi 0, Real.exp (-y)*(volume.real (level (G j) y)-volume.real (H j y)))| +
        2*C*(l j)^(m+3)))
    (hbest : QC.best Y F=QC.cost Y F 0 x) :
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ∧
    ∃ g : ℕ → Space (m+2) → ℝ,
      (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) ∧
      Tendsto (fun j => ∫ y, |XU.density (G j) (g j) (l j*d j) y -
        XT.profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  obtain ⟨q,hq,hq'⟩ := bound hk hr hd hl hl' hs hG hlittle hc hm hlim hsign hbound htv
  rw [←hbest] at hq'
  have hn : 0<m+2 := by omega
  have hv : Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) := by
    refine XT.converge_of_upper hk.pos (FG.J_pos hs) (XT.spread_pos hn hs)
      (fun j => mul_pos (hl j) (hd j)) ?_ ?_ hq hq'
    · exact hG.mono fun _ hj => (FP.bounds hj.1 hn hs).1
    intro b hb hb'
    exact XU.lower hk hz hf hb hb' hr hd hd' hl hl' hs hG
  exact ⟨hv,(XT.distance_iff hk hz hf hr hd hd' hl hl' hs hG).mp hv⟩

end Planar.ZT
