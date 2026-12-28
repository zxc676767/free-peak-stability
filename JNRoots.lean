import JNBrackets
import JNRows

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

theorem pt_mono' (h : p ≤ q) : point p ≤ point q :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) posD.le

theorem roots {w : Row} (hw : valid w) :
    ∃ a c : ℝ, a ∈ Icc (point w.l) (point w.b) ∧ c ∈ Icc (point w.g) (point w.h) ∧
      point (w.n*(D-w.u)) = deficit w.n a ∧ point (w.n*(D-w.u)) = c-r w.n c := by
  obtain ⟨hn,_,_,hl,hlb,hb,hg,hgh,h₁,h₂,h₃,h₄,_⟩ := hw
  let d := point (w.n*(D-w.u))
  have hp : Continuous (lowTest w.n d) := by unfold lowTest S; fun_prop
  have hq : Continuous (highTest w.n d) := by unfold highTest S; fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (pt_mono' hlb) hp.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨low_left hn (hlb.trans hb) h₁,low_right hn hb h₂⟩)
  obtain ⟨c,hc,hf⟩ := intermediate_value_Icc (pt_mono' hgh) hq.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨high_left h₃,high_right h₄⟩)
  exact ⟨a,c,ha,hc,low_root _ ((pt_pos hl).trans_le ha.1) he,
    high_root _ ((pt_pos hg).trans_le hc.1) hf⟩

theorem pt_mean (n u : ℕ) : point (n*u) = n*point u := by
  simp [point,mul_div_assoc]

theorem pt_deficit (n : ℕ) (hu : u < D) :
    (n:ℝ) - point (n*u) = point (n*(D-u)) := by
  have hd := posD
  rw [point,point,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hu.le]
  field_simp
  ring

end Planar.JN
