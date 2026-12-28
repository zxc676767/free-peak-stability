import ORCentering

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension NJ OP
variable {n : ℕ} {K : Set (Space n)} {U V L : ℕ → Set (Space n)}
  {δ : ℕ → ℝ} {F : Dir n → ℝ}

theorem restrict (h : Aligned K U V L δ F) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) :
    Aligned K (U ∘ l) (V ∘ l) (L ∘ l) (δ ∘ l) F := by
  obtain ⟨C,hC,hc⟩ := h.deficit
  obtain ⟨D,hD,hd⟩ := h.quadratic
  exact ⟨h.body,h.center,h.unit,fun j => h.left (l j),fun j => h.right (l j),
    fun j => h.unitA (l j),fun j => h.unitB (l j),fun j => h.pos (l j),h.scale.comp hl,
    fun j => h.midpoint (l j),h.nearA.comp hl,h.nearB.comp hl,h.nearC.comp hl,
    hl.eventually h.pair,⟨C,hC,fun j => hc (l j)⟩,⟨D,hD,hl.eventually hd⟩,h.square,
    h.trace.comp hl⟩

theorem swap (h : Aligned K U V L δ F) : Aligned K V U L δ (-F) := by
  refine ⟨h.body,h.center,h.unit,h.right,h.left,h.unitB,h.unitA,h.pos,h.scale,
    fun j => (h.midpoint j).trans (mid_comm _ _),h.nearB,h.nearA,h.nearC,
    h.pair.mono fun _ hj => OR.pair_swap hj,h.deficit,?_,h.square.neg,?_⟩
  · obtain ⟨D,hD,hd⟩ := h.quadratic
    refine ⟨D,hD,?_⟩
    filter_upwards [hd] with j hj
    have he : loss (V j) (U j) (L j) = loss (U j) (V j) (L j) := by
      funext x
      rw [loss,loss,add_comm (reach (V j) x)]
    rwa [he]
  exact h.trace.congr (fun j => (OR.err_neg _ _ _ _ _).symm)

variable {m : ℕ} {X : Set (Space (m+2))} {f : Dir (m+2) → ℝ} {E : ℝ}

theorem reverse (h : OQ.Moving X 0 2 f E) : OQ.Moving X 0 2 (-f) E := by
  intro c hc
  obtain ⟨ε,he,hh⟩ := h c hc
  refine ⟨ε,he,?_⟩
  intro Y Z W hy hz hw hi hd ht
  rw [OR.err_neg] at ht
  have hm : OQ.mid W Z=OQ.mid Z W := by
    rw [OQ.mid,OQ.mid,←OR.mid_segment,←OR.mid_segment]
    exact mid_comm _ _
  have hu : OQ.Q Y W Z=OQ.Q Y Z W := by
    unfold OQ.Q OQ.linear OQ.quadratic
    rw [hm]
    ring
  exact (hh Y W Z hy hw hz hi hd ht).trans_eq hu

end Planar.OT