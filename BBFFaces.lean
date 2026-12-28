import BBFBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}


def bound (ε : ℝ) (i : Side n) : ℝ :=
  match i.2 with
  | .inl _ => 1
  | .inr _ => BAV.width n ε

def posFocus (ε : ℝ) : Fin n ⊕ Unit → Space n
  | .inl i => EuclideanSpace.single i 1
  | .inr _ => mark n ε

def focus (ε : ℝ) (i : Side n) :=
  if i.1 then posFocus ε i.2 else -posFocus ε i.2

theorem mem_cut (x : Space n) : x∈cut n ε ↔ ∀ i, normal i x ≤ bound ε i := by
  constructor
  · intro h
    rintro ⟨b,i|⟨⟩⟩
    · cases b
      · exact neg_le.mpr (h.1 i).1
      exact (h.1 i).2
    cases b
    · exact neg_le.mpr (abs_le.mp h.2).1
    exact (abs_le.mp h.2).2
  intro h
  refine ⟨fun i => ⟨neg_le.mp (h (false,.inl i)),h (true,.inl i)⟩,
    abs_le.mpr ⟨neg_le.mp (h (false,.inr ())),h (true,.inr ())⟩⟩

theorem focus_eq (hn : 1<n) (ε : ℝ) (i : Side n) :
    normal i (focus ε i) = bound ε i := by
  obtain ⟨b,i|⟨⟩⟩ := i <;> cases b <;>
    simp [normal,posNormal,focus,posFocus,bound,mark_total hn]

theorem focus_lt (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1)
    (i j : Side n) (h : j ≠ i) : normal j (focus ε i) < bound ε j := by
  have hw := width_gt hn hε
  have hv := mark_coord hn hε
  have hs (i:Fin n) : total n (EuclideanSpace.single i 1)=1 := by
    simp [total_apply,EuclideanSpace.single_apply]
  have hm (i:Fin n) : mark n ε i = BAV.width n ε/(n:ℝ) := rfl
  obtain ⟨b,i|⟨⟩⟩ := i <;> obtain ⟨c,j|⟨⟩⟩ := j <;> cases b <;> cases c <;>
    simp [normal,posNormal,focus,posFocus,bound,mark_total hn,hm,hs,
      EuclideanSpace.single_apply] at h ⊢
  all_goals
    first
    | linarith only [hv.1,hv.2,hw]
    | split <;> first | solve | norm_num | subst_vars; contradiction

def shifted (ε : ℝ) (i : Side n) : Space n := focus ε i - mark n ε
def height (ε : ℝ) (i : Side n) := bound ε i - normal i (mark n ε)

theorem shifted_pole (n : ℕ) (ε : ℝ) : shifted ε (pole n)=0 := sub_self (mark n ε)

theorem shifted_eq (hn : 1<n) (ε : ℝ) (i : Side n) :
    normal i (shifted ε i) = height ε i := by
  rw [shifted,height,map_sub,focus_eq hn]

theorem shifted_lt (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1)
    (i j : Side n) (h : j ≠ i) : normal j (shifted ε i) < height ε j := by
  rw [shifted,height,map_sub]
  exact sub_lt_sub_right (focus_lt hn hε i j h) _

theorem mem_shifted (x : Space n) :
    x∈NJ.center (cut n ε) (mark n ε) ↔ ∀ i, normal i x ≤ height ε i := by
  change mark n ε+x∈cut n ε ↔ _
  rw [mem_cut]
  apply forall_congr'
  intro i
  rw [height,map_add,add_comm,le_sub_iff_add_le]

end Planar.BBF