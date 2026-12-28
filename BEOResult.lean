import BEOCompact
import BEOPayoff
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

theorem constant (hk : PR.Solid K) (hi : 0∈interior K) (hC : NullMeasurableSet C (σ n)) :
    Flow K (fun _ => K) C (fun _ => C) :=
  ⟨hk,hi,fun _ => hk,fun _ => hi,OQ.constant_near _,hC,fun _ => hC,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩

/-- The two moving minima have asymptotically equal values. Neither
sequence of traces needs to converge to a single function. -/
theorem Flow.values [Nontrivial (Space n)] (h : Flow K S C M) (hn : 1<n)
    (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hf : Close U V) :
    Tendsto (fun j => value s c (S j) (U j) (M j)-value s c K (V j) C)
      atTop (𝓝 0) := by
  obtain ⟨Z,R,hR,hZ⟩ := h.minimizers hn hs hc hf
  obtain ⟨W,L,hL,hW⟩ := (constant h.body h.center h.mask).minimizers hn hs hc (refl hf.bound)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h.compare hn hs hc hf hR)
    (h.compare hn hs hc hf hL) (fun j => ?_) (fun j => ?_)
  · rw [hZ j]
    exact sub_le_sub le_rfl (value_le hn hs hc _ _ _ _ _)
  rw [hW j]
  exact sub_le_sub (value_le hn hs hc _ _ _ _ _) le_rfl

theorem Flow.limit [Nontrivial (Space n)] (h : Flow K S C M) (hn : 1<n)
    (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hf : Close U (fun _ => F)) :
    Tendsto (fun j => value s c (S j) (U j) (M j)) atTop (𝓝 (value s c K F C)) := by
  simpa only [sub_add_cancel,zero_add] using (h.values hn hs hc hf).add_const (value s c K F C)

end Planar.BEO
