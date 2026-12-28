import BPBase
import BLEquality
import BLVolumes

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

/-- Strict separation of the two boundaries at every interior mean.
The lower peak is a singleton and the upper peak has positive volume. -/
theorem strict_region (hl : Law s l) (hu : Law s u) (hn : 0 < n)
    (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a) (hsa : s*a < 1) (hc : 0 < c)
    (h₁ : ProfileOf l (BP.low s a)) (h₂ : ProfileOf u (high s c))
    (he : mean l = mean u) :
    (∃ z, level l 0 = {z}) ∧ 0 < volume.real (level u 0) ∧ variance l < variance u := by
  obtain ⟨z,K,hK,h0,hz⟩ := (low_geometric_iff hl ha hsa).mp h₁
  have hzero : level l 0 = {z} := by
    rw [hz 0 (mem_Ici.mpr le_rfl)]
    simp [BP.low,T_zero,min_eq_left ha.le,hK.nonempty]
  have ht (f : Space n → ℝ) (hf : Law s f) (hp : ProfileOf f (high s c)) :
      0 < volume.real (level f 0) := by
    obtain ⟨w,H,hH,_,hw⟩ := (PR.upper_geometric_iff hf hn hc.le).mp hp
    rw [hw 0 (mem_Ici.mpr le_rfl),show high s c 0 = c by simp [BP.high,T_zero]]
    exact (mul_pos (pow_pos hc _) hH.pos).trans_eq (shell_vol H w hc.le).symm
  have h := upper hl hu hn hs hc h₂ he
  refine ⟨⟨z,hzero⟩,ht u hu h₂,h.le.lt_of_ne ?_⟩
  intro e
  have hp := ht l hl (h.eq.mp e)
  letI : NeZero n := ⟨hn.ne'⟩
  letI : Nontrivial (Space n) := by unfold Space; infer_instance
  simp [hzero,Measure.real] at hp

end Planar.BL
