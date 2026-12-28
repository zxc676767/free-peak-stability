import XTWhole
import XTUnique
import XTDensity

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XT
open Dimension ND NP NJ OQ OR HG BL Ref OX XU
variable {n : ℕ} {s : ℝ}

variable {m : ℕ} {Y : Set (Space (m+2))} {G g : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- For the actual recovery densities and any sequence of comparison laws,
    saturation of the median lower coefficient is equivalent to strong L¹
    convergence of the full normalized height losses. This covers arbitrary
    subsequences, including peaks above the reference peak. -/
theorem recovery_iff (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) :
    Tendsto (fun j => BL.tv (G (p j)) (g j)/(l (p j)*d (p j))) atTop
      (𝓝 (QC.best Y F * spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ↔
    Tendsto (fun j => ∫ y, |density (G (p j)) (g j) (l (p j)*d (p j)) y -
      profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  let e := fun j => density (G (p j)) (g j) (l (p j)*d (p j))
  have hδ (j) := mul_pos (hl (p j)) (hd (p j))
  have h₁ := hp.eventually hG
  have hu : ∀ᶠ j in atTop, (∫ y, e j y) =
      2*(BL.tv (G (p j)) (g j)/(l (p j)*d (p j)))/M (G (p j)) := by
    filter_upwards [h₁,hg] with j hj hg'
    exact density_identity hj.1 hg'.1 _
  have hi : ∀ᶠ j in atTop, Integrable (e j) := by
    filter_upwards [h₁,hg] with j hj hg'
    exact density_int hj.1 hg'.1 _
  have ha : ∀ᶠ j in atTop, ∀ᵐ y ∂volume, 0≤e j y :=
    h₁.mono fun j hj => Eventually.of_forall (density_nonneg hj.1 (hδ j) _)
  refine (rate_conversion (u:=fun j => BL.tv (G (p j)) (g j)/(l (p j)*d (p j)))
    (v:=fun j => ∫ y, e j y) (mul_pos hk.pos (FG.J_pos hs))
    ((peak_limit hk hr hl hl' hs hG).comp hp) hu).trans ?_
  refine whole_rigidity (by omega) hs hi ha ?_ (best_nn hk hz F)
  intro y z hy hyz r hr'
  rw [←one_div,←one_div] at hr'
  have h := pair_lower hk hz hf hr hd hd' hl hl' hs hG hy hyz hr'
  filter_upwards [hp.eventually h,h₁,hg] with j hj hgj hg'
  unfold e
  rw [density_ratio hgj.1 hg'.1 (hδ j) hy,
    density_ratio hgj.1 hg'.1 (hδ j) (hy.trans hyz)]
  exact hj (g j) hg'.1 hg'.2

end Planar.XT
