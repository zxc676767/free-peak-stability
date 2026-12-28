import CXArc

/-! Continuity on positive log levels, without assumptions at zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Ref CX
variable {s : ℝ} {F : ℝ → ℝ}

theorem cont (h : Arc s F) : ContinuousOn F (Ioi 0) := by
  intro x hx
  have hp := T_pos s hx
  let B := fun y => T s y * F x / T s x
  have hb : Continuous B := ((T_continuous s).mul continuous_const).div_const _
  have he : B x = F x := mul_div_cancel_left₀ _ hp.ne'
  have lo : Continuous (fun y => min (F x) (B y)) := continuous_const.min hb
  have hi : Continuous (fun y => max (F x) (B y)) := continuous_const.max hb
  have hl := lo.tendsto x
  have hu := hi.tendsto x
  simp only [he,min_self,max_self] at hl hu
  apply ContinuousAt.continuousWithinAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rcases lt_or_ge y x with hyx|hxy
    · exact min_le_of_right_le ((div_le_iff₀' hp).mpr (h.ratio y x hy hyx))
    · exact min_le_of_left_le (h.mono hx hy hxy)
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rcases lt_or_ge x y with hxy|hyx
    · exact le_max_of_le_right ((le_div_iff₀' hp).mpr (h.ratio x y hx hxy))
    · exact le_max_of_le_left (h.mono hy hx hyx)

end Planar.PR