import ZZFAttain
import ZZFPrice

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u y z : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {f q : Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Sharp loss at one pair on opposite sides of the median forces
a minimizer without a scalar dilation, provided signed first variations
vanish. The comparison levels may shift and their peaks are unrestricted. -/
theorem fit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (hy : 0<y) (hyb : y<XT.cut (m+2) s) (hbz : XT.cut (m+2) s<z)
    (hy' : Tendsto (fun j => XU.density (G j) (g j) (l j*d j) y) atTop
      (𝓝 (XT.profile (m+2) s (QC.best Y F) y)))
    (hz' : Tendsto (fun j => XU.density (G j) (g j) (l j*d j) z) atTop
      (𝓝 (XT.profile (m+2) s (QC.best Y F) z)))
    (hv : ∀ t>0, Tendsto (fun j => (volume.real (level (G j) t) -
      volume.real (HI.slice (g j) (M (G j)) t))/(l j*d j)) atTop (𝓝 0)) :
    ∃ x, QC.best Y F=QC.cost Y F 0 x := by
  have hyz := hyb.trans hbz
  have h := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => y) (b:=fun _ => z)
    (fun _ => hy) (fun _ => hyz)
  have hv' := gap_limit hk hz hf hr hd hd' hl hl' hG h₀ hy hyz hv
  refine attain h (price_limit hs hl' hy hyb hbz hy' hz' hv') ?_
  filter_upwards [hG,hg] with j hj hq
  obtain ⟨w,hw⟩ := pick hs hj.1 hq.1 hq.2 (hd j) (hl j) hy hyz
  rw [PC.sections (R j) (hl j) hj.2 hy,PC.sections (R j) (hl j) hj.2 (hy.trans hyz)] at hw
  exact ⟨w,hw⟩

end Planar.ZZ
