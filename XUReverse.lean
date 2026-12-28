import QEMotion
import ORCentering
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)}
  {d : ℕ → ℝ} {F : Dir n → ℝ}

theorem reverse (h : QC.Motion K S H d F) : QC.Motion K H S d (-F) where
  pos := h.pos
  body := h.body
  interior := h.interior
  left := h.right
  right := h.left
  first := h.last
  last := h.first
  scale := h.scale
  small := h.small
  square := h.square.neg
  trace₁ := h.trace₂.congr' (Eventually.of_forall fun _ => (OR.err_neg ..).symm)
  trace₂ := h.trace₁.congr' (Eventually.of_forall fun _ => (OR.err_neg ..).symm)

theorem best_neg (K : Set (Space n)) (F : Dir n → ℝ) :
    QC.best K (-F) = QC.best K F := by
  suffices QC.values K (-F) = QC.values K F by rw [QC.best,QC.best,this]
  have h (G : Dir n → ℝ) : QC.values K G ⊆ QC.values K (-G) := by
    rintro _ ⟨b,x,rfl⟩
    refine ⟨-b,-x,?_⟩
    unfold QC.cost
    apply integral_congr_ae
    filter_upwards with ω
    rw [Pi.neg_apply,map_neg,←neg_add,neg_sub_neg,abs_sub_comm]
  exact Subset.antisymm (by simpa only [neg_neg] using h (-F)) (h F)

theorem optimum_reverse [Nontrivial (Space n)] (h : QC.Motion K S H d F) :
    Tendsto (fun j => QC.fit (H j) (S j) (d j)) atTop (𝓝 (QC.best K F)) := by
  simpa only [best_neg] using (reverse h).optimum

end Planar.XU
