import JPSegment
import JPResample
import JPLengths

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

abbrev Sample (j : ℕ) := Input (width j)
abbrev Ω := (j : ℕ) → Sample j
abbrev input (j : ℕ) : Measure (Sample j) := source (width j)
instance input_prob (j : ℕ) : IsProbabilityMeasure (input j) := by
  letI := JH.cond_prob (width_pos j)
  unfold input source
  infer_instance
def inputs := Measure.infinitePi input
instance inputs_prob : IsProbabilityMeasure inputs := by unfold inputs;infer_instance

def index (r i : ℕ) := if hr : 0 < r then (offset_index hr (Nat.succ_pos i)).exists.choose else 0

def stream (r : ℕ) (β : ℝ) (z : Ω) : SeqR := fun i =>
  block r β (width (index r i)) (z (index r i)) (i-offset r (index r i))

theorem stream_meas (h : Rate r β) : Measurable (stream r β) :=
  measurable_pi_lambda _ fun _ =>
    ((measurable_pi_apply _).comp (block_meas h (width_pos _))).comp (measurable_pi_apply _)

def path (r : ℕ) (β : ℝ) : Measure SeqR := inputs.map (stream r β)
theorem path_prob (h : Rate r β) : IsProbabilityMeasure (path r β) :=
  isProbabilityMeasure_map (stream_meas h).aemeasurable

theorem stream_at (hr : 0 < r) (hi : i < r*width j) (z : Ω) :
    stream r β z (offset r j+i) = block r β (width j) (z j) i := by
  have he : index r (offset r j+i) = j := by
    rw [index,dif_pos hr]
    have H := offset_index hr (Nat.succ_pos (offset r j+i))
    exact H.unique H.exists.choose_spec ⟨by omega,by rw [offset_succ];omega⟩
  rw [stream,he,Nat.add_sub_cancel_left]

theorem initial_same (hr : 0 < r) (j : ℕ) (z : Ω) (y : Sample j) :
    pre (offset r j) (stream r β (Function.update z j y)) = pre (offset r j) (stream r β z) := by
  funext i
  have he : index r i.val ≠ j := by
    rw [index,dif_pos hr]
    have hi := (offset_index hr (Nat.succ_pos i.val)).exists.choose_spec.1
    intro ht
    rw [ht] at hi
    exact not_lt_of_ge i.isLt hi
  simp only [pre,stream,Function.update_of_ne he]

abbrev initial (r : ℕ) (β : ℝ) (n : ℕ) := marginal (path r β) n

theorem cut_law (h : Rate r β) (ht : t ≤ r*width j) :
    (initial r β (offset r j + t)).map (cut (offset r j) t) =
      (initial r β (offset r j)).prod (part r β (width j) t) := by
  let f := pre (offset r j) ∘ stream r β
  let g := pre t ∘ block r β (width j)
  have hf := (pre_meas (offset r j)).comp (stream_meas h)
  have hg := (pre_meas t).comp (block_meas h (width_pos j))
  have hj := joint input j hf hg (initial_same h.r_pos j)
  have he : cut (offset r j) t ∘ (pre (offset r j+t) ∘ stream r β) = fun z => (f z,g (z j)) := by
    funext z
    simp only [Function.comp_apply,cut_apply]
    refine Prod.ext rfl ?_
    funext i
    exact stream_at h.r_pos (i.isLt.trans_le ht) z
  unfold initial marginal path
  rw [Measure.map_map (pre_meas _) (stream_meas h),Measure.map_map (pre_meas _) (stream_meas h),
    Measure.map_map (cut _ _).measurable ((pre_meas _).comp (stream_meas h)),he]
  exact hj

theorem append (h : Rate r β) (ht : t ≤ r*width j)
    (hf : Cert (initial r β (offset r j)) R v a)
    (hg : Cert (part r β (width j) t) T w b) :
    Cert (initial r β (offset r j+t)) (plus R T) (v+w) (a+b) := by
  have e := chart_cut (offset r j) t
  exact (hf.prod hg).pull (e:=cut _ _) ⟨⟨(cut _ _).measurable,cut_law h ht⟩,e.vol,e.linear⟩

end Planar.JP
