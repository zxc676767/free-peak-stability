import JXTaylorJet

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {p : ℝ}

def G₀ (n : ℕ) (p c : ℝ) := (n+1:ℝ) *
  (omitted n p - omitted n p / ((1+c)*Cap.P n c p))

def G₁ (n : ℕ) (p c : ℝ) := (n+1:ℝ) *
  (deriv (omitted n) p - (deriv (omitted n) p*Cap.P n c p -
    omitted n p*deriv (Cap.P n c) p) / ((1+c)*(Cap.P n c p)^2))

def G₂ (n : ℕ) (p c : ℝ) := (n+1:ℝ) * deriv (deriv (omitted n)) p -
  (Cap.forcing n p c * Cap.P n c p +
    2*(n+1:ℝ)*omitted n p * Delta.detAt (Cap.P n c) p) / ((1+c)*(Cap.P n c p)^3)

theorem o_zero (hx : 0 < 1+c) (n : ℕ) (p : ℝ) :
    deriv (fun t => Cap.P n t p) c =
      ((p+n) * Cap.P n c p - (n+1:ℝ)*omitted n p*c^n)/(1+c) :=
  (eq_div_iff hx.ne').mpr (by rw [mul_comm]; exact Cap.ode_zero n p c)

theorem derivative_zero (hx : 0 < 1+c) (hc : 0 < Cap.P n c p) :
    HasDerivAt (fun t => remainder n t p) (c^n * G₀ n p c) c := by
  have ha := (Cap.diff_c n p c).hasDerivAt.log hc.ne'
  have hb := (((hasDerivAt_id' c).const_add 1).log hx.ne').const_mul (p+n)
  have hd := ((hasDerivAt_id' c).pow (n+1)).const_mul (omitted n p)
  convert (ha.sub hb).add hd using 1
  rw [o_zero hx n p,G₀,Nat.cast_succ,Nat.add_sub_cancel]
  field_simp [hx.ne',hc.ne']
  ring

theorem derivative_one (hx : 0 < 1+c) (hc : 0 < Cap.P n c p) :
    HasDerivAt (jetOne n p) (c^n * G₁ n p c) c := by
  have ha := (Cap.diff_dc n p c).hasDerivAt.div (Cap.diff_c n p c).hasDerivAt hc.ne'
  have hb := ((hasDerivAt_id' c).const_add 1).log hx.ne'
  have hd := ((hasDerivAt_id' c).pow (n+1)).const_mul (deriv (omitted n) p)
  have he : deriv (fun t => deriv (Cap.P n t) p) c =
      ((p+n)*deriv (Cap.P n c) p + Cap.P n c p -
        (n+1:ℝ)*deriv (omitted n) p*c^n)/(1+c) :=
    (eq_div_iff hx.ne').mpr (by rw [mul_comm]; exact Cap.ode_one n p c)
  convert (ha.sub hb).add hd using 1
  rw [o_zero hx n p,he,G₁,Nat.cast_succ,Nat.add_sub_cancel]
  field_simp [hx.ne',hc.ne']
  ring

theorem derivative_two (hx : 0 < 1+c) (hc : 0 < Cap.P n c p) :
    HasDerivAt (jetTwo n p) (c^n * G₂ n p c) c := by
  have ha := (Cap.det_differentiable n p c).hasDerivAt.neg.div
    ((Cap.diff_c n p c).hasDerivAt.pow 2) (pow_ne_zero 2 hc.ne')
  have hd := ((hasDerivAt_id' c).pow (n+1)).const_mul (deriv (deriv (omitted n)) p)
  have he : deriv (fun t => Delta.detAt (Cap.P n t) p) c =
      (2*(p+n)*Delta.detAt (Cap.P n c) p + Cap.forcing n p c*c^n)/(1+c) :=
    (eq_div_iff hx.ne').mpr (by rw [mul_comm]; exact Cap.det_ode n p c)
  convert ha.add hd using 1
  rw [o_zero hx n p,he,G₂,Nat.cast_succ,Nat.add_sub_cancel]
  norm_num
  field_simp [hx.ne',hc.ne']
  ring

end Planar.JX
