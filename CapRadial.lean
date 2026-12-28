import Geometry

/-! The Euclidean flat-top density in arbitrary dimension.
An integration by parts over the radial shell gives a recursion valid
at negative exponents, with continuity rather than differentiability
required at the singular boundary. -/

noncomputable section
open MeasureTheory Set Filter
open Planar.Geometry (power)
namespace Planar.Cap

variable {n : ℕ} {c p : ℝ}

def shell (n : ℕ) (c p : ℝ) :=
  ∫ t in (0:ℝ)..1, t^p * (1+c-t)^n

def radial (n : ℕ) (c p : ℝ) :=
  c^n + n * shell (n-1) c p

theorem shell_integrable (n : ℕ) (c : ℝ) (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => t^p * (1+c-t)^n) volume 0 1 := by
  have hi : IntervalIntegrable (fun t : ℝ => t^p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  exact hi.mul_continuousOn (by fun_prop)

theorem shell_identity (n : ℕ) (c : ℝ) (hp : -1 < p) :
    (p+1) * shell n c p = radial n c (p+1) := by
  have hpos : 0 < p+1 := by linarith
  let f := fun t : ℝ => t^(p+1) * (1+c-t)^n
  let df := fun t : ℝ => (p+1) * (t^p * (1+c-t)^n) -
    n * (t^(p+1) * (1+c-t)^(n-1))
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (df x) x := by
    have hp' := Real.hasDerivAt_rpow_const (x:=x) (p:=p+1) (Or.inl hx.1.ne')
    have hg := (((hasDerivAt_id' x).const_sub (1+c)).pow n)
    convert hp'.mul hg using 1
    unfold df
    rw [add_sub_cancel_right]
    ring
  have hi := (shell_integrable n c hp).const_mul (p+1)
  have hj := (shell_integrable (n-1) c (show -1 < p+1 by linarith)).const_mul (n:ℝ)
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    exact (continuous_id'.rpow_const (fun _ => Or.inr hpos.le)).mul (by fun_prop)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf hd (hi.sub hj)
  unfold df f at e
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,Real.one_rpow,Real.zero_rpow hpos.ne',
    one_mul,zero_mul,sub_zero,show 1+c-1=c by ring] at e
  unfold radial shell
  linarith only [e]

theorem radial_succ (n : ℕ) (c : ℝ) (hp : -1 < p) :
    radial (n+1) c p = c^(n+1) + (n+1:ℝ)/(p+1) * radial n c (p+1) := by
  rw [← shell_identity n c hp,radial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have hn : 0 < p+1 := by linarith
  field_simp
  ring

theorem radial_pos (n : ℕ) (hc : 0 < c) (hp : -1 < p) :
    0 < radial n c p := by
  induction n generalizing p with
  | zero => simp [radial]
  | succ n ih =>
    rw [radial_succ n c hp]
    have hn : 0 < p+1 := by linarith
    exact add_pos (pow_pos hc _) (mul_pos (by positivity) (ih (by linarith)))

end Planar.Cap
