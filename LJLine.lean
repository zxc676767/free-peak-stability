import LJBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}

open KD (frac ratio_in)

def P (m i : ℕ) := blend (n:=n) (frac m i)
def step (W : Space n → ℝ) (m i : ℕ) (z : Space n × Space n) :=
  W (P m (i+1) z)-W (P m i z)

theorem mesh_first (m : ℕ) (z : Space n × Space n) : P m 0 z = z.1 := by simp [P,blend,frac]
theorem mesh_last (m : ℕ) (z : Space n × Space n) : P m (m+2) z = z.2 := by
  have he : frac m (m+2) = 1 := by
    unfold frac;push_cast; exact div_self (by positivity)
  simp [P,blend,he]

structure Control (S : Base n) (H D W : Space n → ℝ) (t : ℝ) : Prop where
  weight : t ∈ KD.I
  defect : ∀ x ∈ S.carrier, 0 ≤ D x
  chord : ∀ z : Space n × Space n, z.1 ∈ S.carrier → z.2 ∈ S.carrier →
    KD.Control (fun r => H (blend r z)) (fun r => D (blend r z)) (fun r => W (blend r z)) t

theorem Control.line (h : Control S H D W t) (m : ℕ)
    {d : Space n × Space n} (hd : d.1 ∈ S.carrier ∧ d.2 ∈ S.carrier) :
    ((1-t)*t)*|H d.1-H d.2| ≤ 2*(step W m 0 d-step W m (m+1) d) +
      D (P m 1 d)+D (P m 0 d)+
      ∑ i ∈ Finset.range (m+1), (D (P m (i+1) d)+D (P m (i+2) d)) := by
  have hl := (h.chord d hd.1 hd.2).line m (d:=(0,1)) (by norm_num [KD.I])
  simpa only [KD.step,KD.P,Prod.fst,Prod.snd,mul_zero,mul_one,zero_add,P,step,
    show blend 0 d=d.1 by simp [blend],show blend 1 d=d.2 by simp [blend]] using hl

end Planar.LJ
