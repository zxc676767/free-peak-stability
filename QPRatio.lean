import QPLimit

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem ratio {d : ℕ → ℝ} {C : ℝ} (hd : ∀ n : ℕ, 0 < n →
    |d n - β*n| ≤ C * Real.sqrt n) :
    Tendsto (fun n => d n/n) atTop (𝓝 β) := by
  have hh := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq,div_sub' hn'.ne',mul_comm (n:ℝ) β,Function.comp_apply,abs_div,abs_of_pos hn']
  refine (div_le_div_of_nonneg_right (hd _ hn) hn'.le).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hn'
  have hs' := Real.sq_sqrt hn'.le
  exact (div_eq_div_iff hn'.ne' hs.ne').mpr (by nlinarith [congrArg (C*·) hs'])

theorem cumulant {d : ℕ → ℝ} (h : Rate r β)
    (hd : ∀ j, d (B r (j+1)) = thirdSum r β (j+1)) :
    Tendsto (fun j => d (B r (j+1)) / (Real.sqrt (B r (j+1)))^3)
      atTop (𝓝 ((-(QB.v r β)^3/135) * Real.sqrt β ^ 3)) := by
  apply (h.third_limit.mul_const (Real.sqrt β ^ 3)).congr'
  filter_upwards with j
  rw [hd,L,Real.sqrt_mul h.pos.le,mul_pow]
  have hb := h.B_pos j
  have hp := h.pos
  field_simp
  ring

end Planar.QP
