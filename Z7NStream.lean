import Z7PBase
import JPConcatenate
import JPScale
import JBImage

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open QP JP
abbrev Tape := ℝ × SeqR
abbrev Blocks := ℕ → Tape → SeqR
abbrev Ω := ℕ → Tape
abbrev input (_ : ℕ) : Measure Tape := Z7P.source
def inputs : Measure Ω := Measure.infinitePi input
instance inputs_prob : IsProbabilityMeasure inputs := by unfold inputs; infer_instance
def stream (B : Blocks) (z : Ω) : SeqR := fun i =>
  B (index 1 i) (z (index 1 i)) (i-offset 1 (index 1 i))
def process (B : Blocks) : Measure SeqR := inputs.map (stream B)
abbrev initial (B : Blocks) (n : ℕ) := marginal (process B) n
abbrev piece (B : Blocks) (j t : ℕ) := Z7P.source.map (pre t ∘ B j)

variable {B : Blocks} {R : ℕ → Measure ℝ} {β : ℝ} {j t i : ℕ}

structure Good (B : Blocks) (R : ℕ → Measure ℝ) (β : ℝ) : Prop where
  pos : 0 < β
  meas : ∀ j, Measurable (B j)
  partial_block : ∀ j t, 0 < t → t ≤ width j → ∃ P a, Cert (piece B j t) P (β*t) a
  complete : ∀ j, ∃ a, Cert (piece B j (width j)) (R j) (β*width j) a

theorem Good.measurable (h : Good B R β) : Measurable (stream B) :=
  measurable_pi_lambda _ fun _ =>
    ((measurable_pi_apply _).comp (h.meas _)).comp (measurable_pi_apply _)

theorem Good.prob (h : Good B R β) : IsProbabilityMeasure (process B) :=
  isProbabilityMeasure_map h.measurable.aemeasurable

theorem stream_at (B : Blocks) (hi : i < width j) (z : Ω) :
    stream B z (offset 1 j+i) = B j (z j) i := by
  have he : index 1 (offset 1 j+i) = j := by
    rw [index,dif_pos one_pos]
    have H := offset_index one_pos (Nat.succ_pos (offset 1 j+i))
    exact H.unique H.exists.choose_spec ⟨by omega,by rw [offset_succ,one_mul];omega⟩
  rw [stream,he,Nat.add_sub_cancel_left]

theorem initial_same (B : Blocks) (j : ℕ) (z : Ω) (y : Tape) :
    pre (offset 1 j) (stream B (Function.update z j y)) = pre (offset 1 j) (stream B z) := by
  funext i
  have he : index 1 i.val ≠ j := by
    rw [index,dif_pos one_pos]
    have hi := (offset_index one_pos (Nat.succ_pos i.val)).exists.choose_spec.1
    intro ht
    rw [ht] at hi
    exact not_lt_of_ge i.isLt hi
  simp only [pre,stream,Function.update_of_ne he]


theorem Good.cut_law (h : Good B R β) (ht : t ≤ width j) :
    (initial B (offset 1 j + t)).map (cut (offset 1 j) t) =
      (initial B (offset 1 j)).prod (piece B j t) := by
  let f := pre (offset 1 j) ∘ stream B
  let g := pre t ∘ B j
  have hf := (pre_meas (offset 1 j)).comp h.measurable
  have hg := (pre_meas t).comp (h.meas j)
  have hj := joint (A:=fun _ => Tape) input j hf hg (initial_same B j)
  have he : cut (offset 1 j) t ∘ (pre (offset 1 j+t) ∘ stream B) = fun z => (f z,g (z j)) := by
    funext z
    simp only [Function.comp_apply,cut_apply]
    refine Prod.ext rfl ?_
    funext i
    exact stream_at B (i.isLt.trans_le ht) z
  unfold initial marginal process
  rw [Measure.map_map (pre_meas _) h.measurable,Measure.map_map (pre_meas _) h.measurable,
    Measure.map_map (cut _ _).measurable ((pre_meas _).comp h.measurable),he]
  exact hj

theorem Good.append {P T : Measure ℝ} {a b : ℝ} (h : Good B R β) (ht : t ≤ width j)
    (hf : Cert (initial B (offset 1 j)) P (β*offset 1 j) a)
    (hg : Cert (piece B j t) T (β*t) b) :
    Cert (initial B (offset 1 j+t)) (plus P T) (β * ((offset 1 j+t:ℕ):ℝ)) (a+b) := by
  rw [Nat.cast_add,mul_add]
  have e := chart_cut (offset 1 j) t
  exact (hf.prod hg).pull (e:=cut _ _) ⟨⟨(cut _ _).measurable,h.cut_law ht⟩,e.vol,e.linear⟩

theorem Good.empty_initial (h : Good B R β) : initial B 0 = raw 0 := by
  letI := h.prob
  change (process B).map (pre 0) = _
  rw [show pre 0 = fun _ => (0:Vec 0) from funext fun _ => Subsingleton.elim _ _,
    Measure.map_const,measure_univ,one_smul]
  exact (Measure.pi_of_empty (fun _ : Fin 0 => CX.noise) (0:Vec 0)).symm

theorem Good.past (h : Good B R β) (j : ℕ) :
    ∃ P a, Cert (initial B (offset 1 j)) P (β*offset 1 j) a := by
  induction j with
  | zero =>
    rw [offset_zero,h.empty_initial,Nat.cast_zero,mul_zero]
    exact ⟨_,_,void⟩
  | succ j ih =>
    obtain ⟨P,a,g⟩ := ih
    obtain ⟨b,hb⟩ := h.complete j
    rw [offset_succ,one_mul]
    exact ⟨_,_,h.append le_rfl g hb⟩

theorem Good.prefixes (h : Good B R β) (n : ℕ) :
    ∃ P a, Cert (initial B n) P (β*n) a := by
  by_cases hn : 0 < n
  · obtain ⟨j,⟨hj,hj'⟩,_⟩ := offset_index one_pos hn
    rw [offset_succ,one_mul] at hj'
    obtain ⟨P,a,g⟩ := h.past j
    obtain ⟨T,b,t⟩ := h.partial_block j (n-offset 1 j) (by omega) (by omega)
    have e := h.append (by omega : n-offset 1 j ≤ width j) g t
    rw [Nat.add_sub_of_le hj.le] at e
    exact ⟨_,_,e⟩
  rw [show n = 0 by omega,h.empty_initial,Nat.cast_zero,mul_zero]
  exact ⟨_,_,void⟩

theorem Good.series (h : Good B R β) :
    ∃ p : Family, Series (process B) p ∧ ∀ n, varN (process B) p n = β*n := by
  have h' (n : ℕ) : ∃ p, Density (initial B n) p ∧ variance (initial B n) p = β*n := by
    obtain ⟨P,a,g⟩ := h.prefixes n
    obtain ⟨p,hp,hv,_⟩ := g.realize
    exact ⟨p,hp,hv⟩
  choose p hp hv using h'
  refine ⟨p,⟨h.prob,hp,?_⟩,hv⟩
  intro n hn
  exact (mul_pos h.pos (by positivity : (0:ℝ)<n)).trans_eq (hv n).symm

end Planar.Z7N
