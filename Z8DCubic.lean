import Z8BHyper
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


def cut (x : ℝ) := x+x^2/2

theorem cutD (x : ℝ) : HasDerivAt cut (1+x) x := by
  have h := hasDerivAt_id' x
  convert h.add ((h.pow 2).div_const 2) using 1
  ring

theorem exp_cut (hu : 0 ≤ u) : 1-u ≤ Real.exp (-cut u) := by
  rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)]
  apply sub_nonneg.mp
  refine Z8B.nonneg_aux (f:=fun x => 1-(1-x)*Real.exp (cut x))
    (g:=fun x => x^2*Real.exp (cut x)) hu (by norm_num [cut]) ?_
    (fun _ _ => by positivity)
  intro x
  convert ((((hasDerivAt_id' x).const_sub 1).mul (cutD x).exp).const_sub 1) using 1
  ring

theorem cubic (hu : 0 ≤ u) :
    u^2*(1+u/3) ≤ 2*((u-1)*cut u+1-Real.exp (-cut u)) := by
  apply sub_nonneg.mp
  refine Z8B.nonneg_aux
    (f:=fun x => 2*((x-1)*cut x+1-Real.exp (-cut x))-x^2*(1+x/3))
    (g:=fun x => 2*(1+x)*(Real.exp (-cut x)-(1-x))) hu (by norm_num [cut]) ?_
    (fun x hx => mul_nonneg (by positivity) (sub_nonneg.mpr (exp_cut hx)))
  intro x
  have h := hasDerivAt_id' x
  have hf := ((((h.sub_const 1).mul (cutD x)).add_const 1).sub (cutD x).neg.exp).const_mul 2
  convert hf.sub ((h.pow 2).mul ((h.div_const 3).const_add 1)) using 1
  unfold cut
  ring

theorem second_lower (hu : 0 ≤ u)
    (hh : ∀ c : ℝ, 0 ≤ c → 2*((u-1)*c+1-Real.exp (-c)) ≤ v) :
    u^2*(1+u/3) ≤ v :=
  (cubic hu).trans (hh (cut u) (by unfold cut; positivity))

end Planar.Z8D