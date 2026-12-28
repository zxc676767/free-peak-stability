import LTBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.LT
open Dimension
variable {n : ℕ} {A B C : Set (Space n)}

open BL

theorem gap_of_unit (ha : IsCompact A) (hc : IsCompact C)
    (hA : volume.real A=1) (hh : 1 ≤ volume.real C) :
    HG.delta C A ≤ 2*volume.real (C \ A) := by
  have h₁ := measureReal_inter_add_diff ha.measurableSet (μ:=volume) hc.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff hc.measurableSet (μ:=volume) ha.measure_lt_top.ne
  rw [inter_comm] at h₂
  unfold HG.delta
  linarith only [h₁,h₂,hA,hh]

theorem compare_pair (ha : PR.Solid A) (hb : PR.Solid B) (hc : IsCompact C)
    (hA : volume.real A=1) (hB : volume.real B=1)
    (hh : 1 ≤ volume.real C) (u v : Space n) :
    HG.delta (shell A (-v+u) 1) B ≤
      2*volume.real (C \ shell A u 1) + 2*volume.real (C \ shell B v 1) := by
  have hu : volume.real (shell A u 1) = 1 := by rw [shell_vol _ _ zero_le_one,one_pow,hA,one_mul]
  have hv : volume.real (shell B v 1) = 1 := by rw [shell_vol _ _ zero_le_one,one_pow,hB,one_mul]
  have h := HG.delta_triangle (shell_compact ha u 1) hc (shell_compact hb v 1)
  rw [HG.delta_symm (shell A u 1) C] at h
  have he := HG.delta_shell (shell A u 1) (shell B v 1) (-v) one_pos
  rw [one_pow,one_mul,JS.shell_double,JS.shell_double,neg_add_cancel,
    show shell B 0 1=B by simp [shell]] at he
  rw [he]
  exact h.trans (add_le_add (gap_of_unit (shell_compact ha u _) hc hu hh)
    (gap_of_unit (shell_compact hb v _) hc hv hh))

theorem delta_cap (ha : PR.Solid A) (hb : PR.Solid B)
    (hA : volume.real A=1) (hB : volume.real B=1) :
    HG.delta A B ≤ 2 := by
  have h₁ : volume.real (A \ B) ≤ volume.real A :=
    measureReal_mono diff_subset ha.compact.measure_lt_top.ne
  have h₂ : volume.real (B \ A) ≤ volume.real B :=
    measureReal_mono diff_subset hb.compact.measure_lt_top.ne
  unfold HG.delta
  linarith only [h₁,h₂,hA,hB]

open scoped Pointwise in
theorem mix_comm (A B : Set (Space n)) : JS.mix A B (1/2) = JS.mix B A (1/2) := by
  rw [JS.mix,JS.mix,show (1:ℝ)-1/2=1/2 by norm_num,add_comm]

open scoped Pointwise in
theorem mix_solid (ha : PR.Solid A) (hb : PR.Solid B)
    (hv : 1≤volume.real (JS.mix A B (1/2))) :
    PR.Solid (JS.mix A B (1/2)) :=
  ⟨(ha.compact.smul _).add (hb.compact.smul _),
    (ha.convex.smul _).add (hb.convex.smul _),one_pos.trans_le hv⟩

end Planar.LT

