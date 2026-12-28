import ZTCharge
import ZTNormalize
import XTDistance

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- A common sequence of upper bounds on the actual TV cost, including
    the mass-normalization penalty and the small-height remainder. -/
theorem bound (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R)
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
    ∃ q : ℕ → ℝ, (∀ᶠ j in atTop, FP.dist s (G j) ≤ q j) ∧
      Tendsto (fun j => q j/(l j*d j)) atTop (𝓝 (QC.cost Y F 0 x * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) := by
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
  obtain ⟨ha,hb⟩ := charge (U:=fun j y => level (G j) y) (d:=fun j => l j*d j)
    hs (fun j => mul_pos (hl j) (hd j)) hu hc hm hlim hsign hbound
  exact normalized C hl hd hlittle (XU.peak_limit hk hr hl hl' hs hG) ha hb

end Planar.ZT
