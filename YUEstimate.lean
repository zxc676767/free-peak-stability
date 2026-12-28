import ZTBound
import ZTNormalize
import XTDistance

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YU
open Ref ZT
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s A C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- A common sequence of upper bounds on the actual TV cost, including
    the mass-normalization penalty and the small-height remainder. -/
theorem estimate (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j)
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
    {L P : ℝ → ℝ}
    (hL : (∫ y in Ioi 0, Real.exp (-y)*L y) = A)
    (hP : (∫ y in Ioi 0, Real.exp (-y)*P y) = 0)
    (hlim : ∀ y>0, Tendsto (fun j => delta (level (G j) y) (H j y)/(l j*d j))
      atTop (𝓝 (L y)))
    (hsign : ∀ y>0, Tendsto (fun j => (volume.real (level (G j) y)-volume.real (H j y))/(l j*d j))
      atTop (𝓝 (P y)))
    (hbound : ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y) (H j y)/(l j*d j) ≤ C'*(1+T s y^(m+2)))
    (htv : ∀ᶠ j in atTop, ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
      2*BL.tv (G j) g ≤ M (G j)*(
        (∫ y in Ioi 0, Real.exp (-y)*delta (level (G j) y) (H j y)) +
        |(∫ y in Ioi 0, Real.exp (-y)*(volume.real (level (G j) y)-volume.real (H j y)))| +
        2*C*(l j)^(m+3))) :
    ∃ q : ℕ → ℝ, (∀ᶠ j in atTop, FP.dist s (G j) ≤ q j) ∧
      Tendsto (fun j => q j/(l j*d j)) atTop (𝓝 (A / (2*(volume.real Y*FG.J (m+2) s 0)))) := by
  let U := fun j => (∫ y in Ioi 0, Real.exp (-y)*delta (level (G j) y) (H j y))
  let V := fun j => (∫ y in Ioi 0, Real.exp (-y)*(volume.real (level (G j) y)-volume.real (H j y)))
  let q := fun j => M (G j)*(U j+|V j|+2*C*(l j)^(m+3))/2
  refine ⟨q,?_,?_⟩
  · filter_upwards [htv] with j hj
    obtain ⟨g,hg,hg',hu⟩ := hj
    refine (FP.upper hg hg').trans ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr ?_)
    exact hu
  have hu : ∀ᶠ j in atTop, ∀ y>0, IsCompact (level (G j) y) :=
    hG.mono fun _ hj y _ => hj.1.level_compact y
  have ha := integrate (f:=fun j y => delta (level (G j) y) (H j y))
    (C:=C') (d:=fun j => l j*d j) hs (hm.mono fun _ hj => hj.1) hlim
  have hb := integrate (f:=fun j y => volume.real (level (G j) y)-volume.real (H j y))
    (F:=P) (C:=C') (d:=fun j => l j*d j) hs (hm.mono fun _ hj => hj.2) hsign
  rw [hL] at ha
  rw [hP] at hb
  refine normalized C hl hd hlittle (XU.peak_limit hk hr hl hl' hs hG) (ha ?_) (hb ?_)
  · filter_upwards [hbound] with j hj
    intro y hy
    rw [abs_of_nonneg (div_nonneg (delta_nn _ _) (mul_pos (hl j) (hd j)).le)]
    exact hj y hy
  filter_upwards [hu,hc,hbound] with j hu' hc' hj
  intro y hy
  rw [abs_div,abs_of_pos (mul_pos (hl j) (hd j))]
  exact (div_le_div_of_nonneg_right (QD.volume_delta (hu' y hy) (hc' y hy)) (mul_pos (hl j) (hd j)).le).trans
    (hj y hy)

end Planar.YU

