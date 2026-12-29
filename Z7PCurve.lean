import Z7PBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

def curve (p C d x : ℝ) := p*Real.log (1-x)-C*Real.log (scale d x)
def slope (p C d x : ℝ) := -p/(1-x)-C*d/(scale d x)
def accel (p C d x : ℝ) := -p/(1-x)^2+C*d^2/(scale d x)^2
variable {p C : ℝ}

theorem curve_deriv (hd : 0 ≤ d) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (curve p C d) (slope p C d x) x := by
  have ht := sub_pos.mpr hx.2
  have hu := scale_pos hd hx.1
  have g : HasDerivAt (scale d) d x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul d).const_add 1
  have h := ((((hasDerivAt_id' x).const_sub 1).log ht.ne').const_mul p).sub
    ((g.log hu.ne').const_mul C)
  convert h using 1
  unfold slope
  field_simp

theorem slope_deriv (hd : 0 ≤ d) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (slope p C d) (accel p C d x) x := by
  have ht := sub_pos.mpr hx.2
  have hu := scale_pos hd hx.1
  have g : HasDerivAt (scale d) d x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul d).const_add 1
  have h := ((hasDerivAt_const x (-p)).div ((hasDerivAt_id' x).const_sub 1) ht.ne').sub
    ((hasDerivAt_const x (C*d)).div g hu.ne')
  convert h using 1
  unfold accel
  field_simp
  ring

theorem curve_concave (hd : 0 ≤ d) (hC : 0 ≤ C) (hK : C*d^2 ≤ p) :
    ConcaveOn ℝ (Ico (0:ℝ) 1) (curve p C d) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f':=slope p C d) (f'':=accel p C d)
    (convex_Ico _ _) (fun x hx => (curve_deriv hd hx).continuousAt.continuousWithinAt)
    (fun x hx => (curve_deriv hd (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (slope_deriv hd (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hy : x ∈ Ico (0:ℝ) 1 := interior_subset hx
  have ht := sub_pos.mpr hy.2
  have hq : 1-x ≤ scale d x := by unfold scale;linarith [hy.1,mul_nonneg hd hy.1]
  unfold accel
  rw [neg_div,add_comm,← sub_eq_add_neg,sub_nonpos]
  exact div_le_div₀ (show 0 ≤ p from (by positivity : 0 ≤ C * d^2).trans hK) hK (by positivity) (pow_le_pow_left₀ ht.le hq 2)


end Planar.Z7P
