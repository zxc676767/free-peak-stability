import ZVBody
import ZTResult
import ZUResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZV
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem real_models (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hr : Recovery Y 0 2 F E d R)
    (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) :
    let H := fun j => ZU.model s (l j) (d j) (G j) x
    ∀ᶠ j in atTop, (∀ y>0, IsCompact (H j y)) ∧
      IntegrableOn (loss (G j) (H j)) (Ioi 0) ∧ IntegrableOn (diff (G j) (H j)) (Ioi 0) ∧
      ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
        2*BL.tv (G j) g ≤ M (G j)*((∫ y in Ioi 0, loss (G j) (H j) y) +
          |∫ y in Ioi 0, diff (G j) (H j) y| +
          2*(4*(volume.real Y+1)*2^(m+3))*(l j)^(m+3)) := by
  intro H
  have ha : Tendsto (fun j => 2*l j) atTop (𝓝 0) := by simpa using hl'.const_mul 2
  have hb : Tendsto (fun j => -s*(2*l j)) atTop (𝓝 0) := by simpa using ha.const_mul (-s)
  filter_upwards [hG,bodies hk hz hr hd' hl hl' hs hG x,
    ha.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),
    hb.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with j hj hw h₁ h₂
  obtain ⟨W,hW,h₀,hb',hH⟩ := hw
  exact trial hj.1 (by omega) hs (hl j) h₁.le h₂.le hW h₀ _ hH hb'

theorem upper (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hlittle : Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (x : Space (m+2)) :
    ∀ r : ℝ, QC.cost Y F 0 x * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)) < r →
      ∀ᶠ j in atTop, FP.dist s (G j)/(l j*d j)<r := by
  obtain ⟨c,_,hc⟩ := ZU.envelope hk hz hf hr hd hd' hl hl' hs hG x
  have ht := real_models hk hz hr hd' hl hl' hs hG x
  exact ZT.upper (H:=fun j => ZU.model s (l j) (d j) (G j) x)
    (C:=4*(volume.real Y+1)*2^(m+3)) hk hz hf hr hd hd' hl hl' hs hG hlittle
    (ht.mono fun _ h => h.1)
    (ht.mono fun _ h => ⟨h.2.1.aestronglyMeasurable,h.2.2.1.aestronglyMeasurable⟩)
    (fun _ hy => ZU.delta_limit hk hz hf hr hd hd' hl hl' hs hG x hy)
    (fun _ hy => ZU.volume_limit hk hz hf hr hd hd' hl hl' hs hG x hy h₀)
    hc (ht.mono fun _ h => h.2.2.2)

theorem matched (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hlittle : Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hbest : QC.best Y F=QC.cost Y F 0 x) :
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ∧
    ∃ g : ℕ → Space (m+2) → ℝ,
      (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) ∧
      Tendsto (fun j => ∫ y, |XU.density (G j) (g j) (l j*d j) y -
        XT.profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := ZU.envelope hk hz hf hr hd hd' hl hl' hs hG x
  have ht := real_models hk hz hr hd' hl hl' hs hG x
  exact ZT.matched (H:=fun j => ZU.model s (l j) (d j) (G j) x)
    (C:=4*(volume.real Y+1)*2^(m+3)) hk hz hf hr hd hd' hl hl' hs hG hlittle
    (ht.mono fun _ h => h.1)
    (ht.mono fun _ h => ⟨h.2.1.aestronglyMeasurable,h.2.2.1.aestronglyMeasurable⟩)
    (fun _ hy => ZU.delta_limit hk hz hf hr hd hd' hl hl' hs hG x hy)
    (fun _ hy => ZU.volume_limit hk hz hf hr hd hd' hl hl' hs hG x hy h₀)
    hc (ht.mono fun _ h => h.2.2.2) hbest

end Planar.ZV
