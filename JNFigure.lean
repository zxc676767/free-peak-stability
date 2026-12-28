import JNAccuracy
import JNRoots
import JNGrid

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

open BL
variable {k : ℝ}

theorem figure {w : Row} (hk : 0 < k) (hw : w ∈ grid) :
    ∃ L U : ℝ, Region w.n 0 k (w.n * point w.u) = Icc L U ∧ L < U ∧
      |L/w.n - point w.x| ≤ 1/2000000 ∧ |U/w.n - point w.y| ≤ 1/2000000 := by
  have hev := valid_grid hw
  obtain ⟨a,c,ha,hc,he,hf⟩ := roots hev
  obtain ⟨hn,hu,hu',hl,_,_,hg,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := hev
  have hm := pt_deficit w.n hu'
  have hp : point (w.n*w.u) ∈ Ioo (0:ℝ) w.n :=
    ⟨pt_pos (Nat.mul_pos hn hu), sub_pos.mp (hm.symm ▸
      pt_pos (Nat.mul_pos hn (Nat.sub_pos_of_lt hu')))⟩
  obtain ⟨a',c',_,_,hₐ,hc',hr,hs,_⟩ := (JI.log_region hn hk).2.2.2 _ hp
  obtain rfl := hₐ a ((pt_pos hl).trans_le ha.1) (hm.trans he)
  obtain rfl := hc' c ((pt_pos hg).trans_le hc.1) (hm.trans hf)
  have hm' : r w.n c = c - point (w.n*(D-w.u)) := by rw [hf,sub_sub_cancel]
  rw [hm,hm'] at hr hs
  rw [← pt_mean]
  have hcst : point E = 1/2000000 := by norm_num [point,E,D]
  rw [← hcst]
  exact ⟨_,_,hr,hs,low_error hn ha h₁ h₂,high_error hn hc h₃ h₄⟩

theorem endpoints (hn : 0 < n) (hk : 0 < k) :
    Region n 0 k 0 = {0} ∧ Region n 0 k n = {(n:ℝ)} :=
  ⟨(JI.log_region hn hk).1,(JI.log_region hn hk).2.1⟩

end Planar.JN
