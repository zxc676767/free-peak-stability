import XTSpread
import FSHSigns

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ZZ
open Ref XT
variable {n : ℕ} {s t x : ℝ}

/-- Midpoint convexity of the reciprocal clock, uniformly in the sign of s. -/
theorem midpoint (s : ℝ) (ht : 0<t) (hx : x∈Ico 0 t) :
    2*(T s t)⁻¹ ≤ (T s (t+x))⁻¹+(T s (t-x))⁻¹ := by
  have h₁ : T s (t-x) = T s t - Real.exp (-s*(t-x))*T s x := by
    have h := T_add s (t-x) x
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have h₂ : Real.exp (-s*(t-x))-Real.exp (-s*t) =
      Real.exp (-s*(t-x))*s*T s x := by
    rw [mul_assoc,←FSH.t_id,mul_sub (Real.exp (-s*(t-x))),mul_one,←Real.exp_add,
      show -s*(t-x)+ -s*x= -s*t by ring]
  have he : (T s (t+x)+T s (t-x))*T s t - 2*T s (t+x)*T s (t-x) =
      Real.exp (-s*(t-x))*T s x^2*(1+Real.exp (-s*t)) := by
    rw [T_add s t x,h₁]
    linear_combination T s t*T s x*h₂ - Real.exp (-s*(t-x))*T s x^2*FSH.t_id s t
  have hp : 0≤(T s (t+x)+T s (t-x))*T s t - 2*T s (t+x)*T s (t-x) := by
    rw [he]; positivity
  have hu := T_pos s ht
  have ha := T_pos s (sub_pos.mpr hx.2)
  have hb := T_pos s (add_pos_of_pos_of_nonneg ht hx.1)
  field_simp
  rw [div_le_div_iff₀ hu (mul_pos hb ha)]
  linarith only [hp]

theorem log_weight_deriv (hn : 0<n) (s : ℝ) (ht : 0<t) :
    HasDerivAt (fun y => Real.log (w n s y))
      ((n:ℝ)*(T s t)⁻¹-(1+(n:ℝ)*s)) t := by
  have hp := w_pos n s ht
  have hd := (w_deriv hn s t).log hp.ne'
  rw [←w_inv hn s ht] at hd
  convert hd using 1
  field_simp
  ring

theorem reflect_le (hn : 0<n) (ht : 0<t)
    (hs : (1+(n:ℝ)*s)/(n:ℝ) ≤ (T s t)⁻¹) (hx : x∈Ico 0 t) :
    w n s (t-x) ≤ w n s (t+x) := by
  let f := fun u => Real.log (w n s (t+u))-Real.log (w n s (t-u))
  let g := fun u => (n:ℝ)*((T s (t+u))⁻¹+(T s (t-u))⁻¹)-2*(1+(n:ℝ)*s)
  have hd (u : ℝ) (hu : u∈Ico 0 t) : HasDerivAt f (g u) u := by
    have h₁ := (log_weight_deriv hn s (add_pos_of_pos_of_nonneg ht hu.1)).comp u
      ((hasDerivAt_id' u).const_add t)
    have h₂ := (log_weight_deriv hn s (sub_pos.mpr hu.2)).comp u
      ((hasDerivAt_id' u).const_sub t)
    convert h₁.sub h₂ using 1
    unfold g
    ring
  have h : MonotoneOn f (Ico 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ico _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have h₁ := (div_le_iff₀' (by positivity : 0<(n:ℝ))).mp hs
    have h₂ := mul_le_mul_of_nonneg_left (midpoint s ht (interior_subset hy)) (Nat.cast_nonneg (α:=ℝ) n)
    unfold g
    linarith only [h₁,h₂]
  have hu := h ⟨le_rfl,ht⟩ hx hx.1
  simp only [f,add_zero,sub_zero,sub_self,sub_nonneg] at hu
  exact (Real.log_le_log_iff (w_pos n s (sub_pos.mpr hx.2))
    (w_pos n s (add_pos_of_pos_of_nonneg ht hx.1))).mp hu

end Planar.ZZ
