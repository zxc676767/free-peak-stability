import XTApplication
import XTApprox
import XUIntegrated

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XT
open Dimension ND NP NJ OQ OR HG BL Ref OX XU
variable {n : ℕ} {s : ℝ}

variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Exact criterion for the infimum over all free-peak comparisons to attain
    the median lower coefficient along the recovery sequence. -/
theorem distance_iff (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B)) :
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ↔
    ∃ g : ℕ → Space (m+2) → ℝ,
      (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) ∧
      Tendsto (fun j => ∫ y, |density (G j) (g j) (l j*d j) y -
        profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  have hn : 0<m+2 := by omega
  have hδ := fun j => mul_pos (hl j) (hd j)
  constructor
  · intro h
    obtain ⟨g,hg,ht⟩ := approximate hn hs (hG.mono fun _ hj => hj.1) hδ h
    exact ⟨g,hg,(recovery_iff hk hz hf hr hd hd' hl hl' hs hG (p:=id) tendsto_id hg).mp ht⟩
  rintro ⟨g,hg,ht⟩
  have hv := (recovery_iff hk hz hf hr hd hd' hl hl' hs hG (p:=id) tendsto_id hg).mpr ht
  refine converge_of_upper (q:=fun j => BL.tv (G j) (g j))
    hk.pos (FG.J_pos hs) (spread_pos hn hs) hδ ?_ ?_ ?_ hv
  · exact hG.mono fun _ hj => (FP.bounds hj.1 hn hs).1
  · intro b hb hb'
    exact XU.lower hk hz hf hb hb' hr hd hd' hl hl' hs hG
  exact hg.mono fun _ hj => FP.upper hj.1 hj.2

end Planar.XT
