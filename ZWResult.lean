import ZWBase
import ZWCap
import ZWLittle

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZW
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem automatic (hk : PR.Solid Y) 
    (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0) := by
  obtain ⟨hn,p,P,hp,hp',hb⟩ := peak hk hr hd hd' hl hl' hs hG hE he
  obtain ⟨C,hc,hz⟩ := cap (by omega) hs
  refine vanish (by omega) hl hl' hd hp hp' he hc ?_
  filter_upwards [hb,hn.eventually hz] with j hj hj'
  rwa [hj] at hj'

theorem sharp (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (hb : (((∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0) ∧
      ∃ x, QC.best Y F=QC.cost Y F 0 x) ∨
      ((∀ y∈Y, -y∈Y) ∧ ∀ᵐ ω ∂σ (m+2), F (-ω) = -F ω)) :
    Tendsto (fun j => FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j))) atTop
      (𝓝 ((QC.best Y F / volume.real Y * XV.rate (m+2) s)/Real.sqrt E)) ∧
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ∧
    ∃ g : ℕ → Space (m+2) → ℝ,
      (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) ∧
      Tendsto (fun j => ∫ y, |XU.density (G j) (g j) (l j*d j) y -
        XT.profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  have hm := automatic hk hr hd hd' hl hl' hs hG hE he
  have hb' := hb.elim id (fun h => ZT.symmetry hk hz hf hr hd hd' h.1 h.2)
  obtain ⟨h₀,x,hx⟩ := hb'
  have ha := ZV.matched hk hz hf hr hd hd' hl hl' hs hG hm h₀ hx
  exact ⟨ZV.normalized hd hl hE he ha.1,ha⟩

end Planar.ZW
