import TZSlope

/-! The elementary exponential mean-value identity is uniform on
bounded moving arguments, including indices where the parameter is zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TZ
open Ref
variable {a b x y z : ℝ}

variable {a b X : ℕ → ℝ} {M : ℝ}

theorem bounded_mul_zero (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, |X n| ≤ M) :
    Tendsto (fun n => a n * X n) atTop (𝓝 0) := by
  apply ha.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a:=M)
  simpa only [Function.comp_apply,Real.norm_eq_abs] using hx

theorem T_factor (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, |X n| ≤ M) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 1) ∧ ∀ n, T (a n) (X n) = r n * X n := by
  choose z hz he using (fun n => T_mvt (a n) (X n))
  have hu : ∀ᶠ n in atTop, |z n| ≤ M := hx.mono (fun n hn => (hz n).trans hn)
  refine ⟨fun n => Real.exp (-a n*z n),?_,he⟩
  have hl := ((bounded_mul_zero ha hu).neg).rexp
  simpa only [neg_zero,Real.exp_zero,neg_mul] using hl

theorem T_limit (ha : Tendsto a atTop (𝓝 0)) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => T (a n) (X n)) atTop (𝓝 x) := by
  have hu : ∀ᶠ n in atTop, |X n| ≤ |x|+1 :=
    hx.abs.eventually_le_const (by linarith)
  obtain ⟨r,hr,he⟩ := T_factor ha hu
  have hh := hr.mul hx
  rw [one_mul] at hh
  exact hh.congr (fun n => (he n).symm)

theorem denominator (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, |X n| ≤ M) :
    Tendsto (fun n => 1 + b n * T (a n) (X n)) atTop (𝓝 1) := by
  obtain ⟨r,hr,he⟩ := T_factor ha hx
  have hh := ((bounded_mul_zero hb hx).mul hr).const_add 1
  rw [zero_mul,add_zero] at hh
  apply hh.congr
  intro n
  rw [he]
  ring

theorem score_error (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, |X n| ≤ M) :
    Tendsto (fun n => score (a n) (b n) (X n) + X n) atTop (𝓝 0) := by
  obtain ⟨r,hr,he⟩ := T_factor ha hx
  have hh := (hr.div (denominator ha hb hx) one_ne_zero).const_sub 1
  rw [div_one,sub_self] at hh
  apply (bounded_mul_zero hh hx).congr
  intro n
  simp only [score,Pi.div_apply,he]
  ring

theorem score_limit (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => score (a n) (b n) x) atTop (𝓝 (-x)) := by
  have hh := (score_error ha hb (X:=fun _ => x) (M:=|x|) (Eventually.of_forall
    fun _ => le_rfl)).sub_const x
  simpa only [add_sub_cancel_right,zero_sub] using hh

theorem den_event (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hx : Tendsto X atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 0 < 1 + b n * T (a n) (X n) := by
  have hu : ∀ᶠ n in atTop, |X n| ≤ |x|+1 :=
    hx.abs.eventually_le_const (by linarith)
  exact (denominator ha hb hu).eventually (lt_mem_nhds zero_lt_one)

end Planar.TZ
