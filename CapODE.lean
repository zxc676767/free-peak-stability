import CapSeries
import LogConcavity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Truncating the binomial differential equation produces a single
boundary term. This identity and both p-derivatives hold for all real
parameters and use no Taylor remainder. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Cap

private def poly (n : ℕ) (v : ℕ → ℝ) (c : ℝ) :=
  ∑ i ∈ Finset.range (n+1), v i * c^i

private theorem poly_diff (n : ℕ) (v : ℕ → ℝ) : Differentiable ℝ (poly n v) := by
  unfold poly
  fun_prop

private theorem poly_jet (n : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    deriv (poly n v) c = ∑ i ∈ Finset.range (n+1), v i * (i * c^(i-1)) := by
  apply HasDerivAt.deriv
  unfold poly
  refine HasDerivAt.sum ?_
  intro i _
  simpa only [mul_one] using ((hasDerivAt_id' c).pow i).const_mul (v i)

private theorem poly_ode (n : ℕ) (v u : ℕ → ℝ) (x c : ℝ)
    (hv : ∀ i : ℕ, (i+1:ℝ) * v (i+1) = (x-i) * v i + u i) :
    (1+c) * deriv (poly n v) c =
      x * poly n v c + poly n u c - (n+1:ℝ)*v (n+1)*c^n := by
  have h0 : deriv (poly n v) c + (n+1:ℝ)*v (n+1)*c^n =
      ∑ i ∈ Finset.range (n+1), ((x-i) * v i + u i) * c^i := by
    rw [poly_jet,Finset.sum_range_succ',Finset.sum_range_succ _ n]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← hv i]
      ring
    · rw [hv n]
  have h1 : c * deriv (poly n v) c =
      ∑ i ∈ Finset.range (n+1), i * v i * c^i := by
    rw [poly_jet,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | zero => simp
    | succ i => rw [Nat.succ_sub_one,pow_succ]; ring
  have h2 : deriv (poly n v) c + (n+1:ℝ)*v (n+1)*c^n + c * deriv (poly n v) c =
      x * poly n v c + poly n u c := by
    rw [h0,h1,← Finset.sum_add_distrib,poly,poly,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [h2]

private theorem coeff_step (n i : ℕ) (p : ℝ) :
    (i+1:ℝ) * coeff n (i+1) p = (p+n-i) * coeff n i p := by
  rw [coeff,coeff,Finset.prod_range_succ,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  have hi : 0 < (i+1:ℝ) := by positivity
  field_simp
  ring

private theorem coeff_jet (n i : ℕ) (p : ℝ) :
    HasDerivAt (coeff n i) (deriv (coeff n i) p) p ∧
    HasDerivAt (deriv (coeff n i)) (deriv (deriv (coeff n i)) p) p := by
  have hc : ContDiff ℝ (1+1) (coeff n i) := by
    unfold coeff
    exact (contDiff_prod (fun _ _ => (contDiff_id.add contDiff_const).sub contDiff_const)).div_const _
  obtain ⟨h1,_,h2⟩ := contDiff_succ_iff_deriv.mp hc
  exact ⟨(h1 p).hasDerivAt, (h2.differentiable le_rfl p).hasDerivAt⟩

private theorem coeff_step_d (n i : ℕ) (p : ℝ) :
    (i+1:ℝ)*deriv (coeff n (i+1)) p =
      (p+n-i) * deriv (coeff n i) p + coeff n i p := by
  have h0 := ((coeff_jet n (i+1) p).1.const_mul (i+1:ℝ))
  have h1 := ((((hasDerivAt_id' p).add_const (n:ℝ)).sub_const (i:ℝ)).mul (coeff_jet n i p).1)
  rw [show (fun t => (i+1:ℝ) * coeff n (i+1) t) =
    (fun t => (t+n-i) * coeff n i t) from funext (coeff_step n i)] at h0
  linarith only [h0.unique h1]

private theorem coeff_step_dd (n i : ℕ) (p : ℝ) :
    (i+1:ℝ)*deriv (deriv (coeff n (i+1))) p =
      (p+n-i) * deriv (deriv (coeff n i)) p + 2 * deriv (coeff n i) p := by
  have h0 := ((coeff_jet n (i+1) p).2.const_mul (i+1:ℝ))
  have h1 := (((((hasDerivAt_id' p).add_const (n:ℝ)).sub_const (i:ℝ)).mul
    (coeff_jet n i p).2).add (coeff_jet n i p).1)
  rw [show (fun t => (i+1:ℝ) * deriv (coeff n (i+1)) t) =
    (fun t => (t+n-i) * deriv (coeff n i) t + coeff n i t) from funext (coeff_step_d n i)] at h0
  linarith only [h0.unique h1]

private theorem dp (n : ℕ) (p c : ℝ) :
    deriv (P n c) p = poly n (fun i => deriv (coeff n i) p) c := by
  apply HasDerivAt.deriv
  unfold P poly
  refine HasDerivAt.sum ?_
  intro i _
  exact (coeff_jet n i p).1.mul_const (c^i)

private theorem ddp (n : ℕ) (p c : ℝ) :
    deriv (deriv (P n c)) p = poly n (fun i => deriv (deriv (coeff n i)) p) c := by
  rw [show deriv (P n c) = fun t => poly n (fun i => deriv (coeff n i) t) c
    from funext (fun t => dp n t c)]
  apply HasDerivAt.deriv
  unfold poly
  refine HasDerivAt.sum ?_
  intro i _
  exact (coeff_jet n i p).2.mul_const (c^i)

private theorem poly_smooth (n : ℕ) (v : ℕ → ℝ) : ContDiff ℝ 1 (poly n v) := by
  unfold poly
  refine ContDiff.sum ?_
  intro i _
  exact contDiff_const.mul (contDiff_id.pow _)

theorem smooth_c (n : ℕ) (p : ℝ) : ContDiff ℝ 1 (fun c => P n c p) :=
  poly_smooth n (fun i => coeff n i p)

theorem smooth_dc (n : ℕ) (p : ℝ) :
    ContDiff ℝ 1 (fun c => deriv (P n c) p) := by
  simp_rw [dp]
  exact poly_smooth n _

theorem smooth_ddc (n : ℕ) (p : ℝ) :
    ContDiff ℝ 1 (fun c => deriv (deriv (P n c)) p) := by
  simp_rw [ddp]
  exact poly_smooth n _

theorem diff_c (n : ℕ) (p : ℝ) : Differentiable ℝ (fun c => P n c p) :=
  poly_diff n (fun i => coeff n i p)

theorem diff_dc (n : ℕ) (p : ℝ) :
    Differentiable ℝ (fun c => deriv (P n c) p) := by
  simp_rw [dp]
  exact poly_diff n _

theorem diff_ddc (n : ℕ) (p : ℝ) :
    Differentiable ℝ (fun c => deriv (deriv (P n c)) p) := by
  simp_rw [ddp]
  exact poly_diff n _

theorem ode_zero (n : ℕ) (p c : ℝ) :
    (1+c)*deriv (fun t => P n t p) c =
      (p+n)*P n c p - (n+1:ℝ) * coeff n (n+1) p * c^n := by
  have h := poly_ode n (fun i => coeff n i p) (fun _ => 0) (p+n) c
    (fun i => by simpa only [add_zero] using coeff_step n i p)
  rw [show poly n (fun _ => 0) c = 0 by simp [poly], add_zero] at h
  exact h

theorem ode_one (n : ℕ) (p c : ℝ) :
    (1+c)*deriv (fun t => deriv (P n t) p) c =
      (p+n)*deriv (P n c) p + P n c p - (n+1:ℝ) * deriv (coeff n (n+1)) p * c^n := by
  simp_rw [dp]
  exact poly_ode n (fun i => deriv (coeff n i) p) (fun i => coeff n i p)
    (p+n) c (fun i => coeff_step_d n i p)

theorem ode_two (n : ℕ) (p c : ℝ) :
    (1+c)*deriv (fun t => deriv (deriv (P n t)) p) c =
      (p+n)*deriv (deriv (P n c)) p + 2*deriv (P n c) p -
      (n+1:ℝ) * deriv (deriv (coeff n (n+1))) p * c^n := by
  have h := poly_ode n (fun i => deriv (deriv (coeff n i)) p)
    (fun i => 2*deriv (coeff n i) p) (p+n) c (fun i => coeff_step_dd n i p)
  have hh : poly n (fun i => 2*deriv (coeff n i) p) c = 2*deriv (P n c) p := by
    rw [dp,poly,poly,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hh] at h
  simp_rw [ddp]
  exact h

def forcing (n : ℕ) (p c : ℝ) := (n+1:ℝ) *
  (coeff n (n+1) p * deriv (deriv (P n c)) p -
   2*deriv (coeff n (n+1)) p * deriv (P n c) p +
   deriv (deriv (coeff n (n+1))) p * P n c p)

theorem forcing_continuous (n : ℕ) (p : ℝ) : Continuous (forcing n p) := by
  have ha := (diff_c n p).continuous
  have hb := (diff_dc n p).continuous
  have hc := (diff_ddc n p).continuous
  exact continuous_const.mul (((continuous_const.mul hc).sub
    (continuous_const.mul hb)).add (continuous_const.mul ha))

private theorem cap_zero (n : ℕ) : P n 0 = fun _ => 1 := by
  ext p
  rw [P,Finset.sum_range_succ']
  simp [coeff]

theorem forcing_zero (n : ℕ) (p : ℝ) :
    forcing n p 0 = (n+1:ℝ) * deriv (deriv (coeff n (n+1))) p := by
  simp [forcing,cap_zero]

theorem det_zero (n : ℕ) (p : ℝ) : Delta.detAt (P n 0) p = 0 := by
  simp [Delta.detAt,cap_zero]

theorem det_differentiable (n : ℕ) (p : ℝ) :
    Differentiable ℝ (fun c => Delta.detAt (P n c) p) :=
  ((diff_dc n p).pow 2).sub ((diff_c n p).mul (diff_ddc n p))

/-- Exact ODE for the determinant in the plateau parameter.
At c = 0 both the initial value and the inhomogeneous term are explicit. -/
theorem det_ode (n : ℕ) (p c : ℝ) :
    (1+c)*deriv (fun t => Delta.detAt (P n t) p) c =
      2*(p+n)*Delta.detAt (P n c) p + forcing n p c * c^n := by
  have ha := (diff_c n p c).hasDerivAt
  have hb := (diff_dc n p c).hasDerivAt
  have hc := (diff_ddc n p c).hasDerivAt
  unfold Delta.detAt forcing
  rw [((hb.pow 2).sub (ha.mul hc)).deriv]
  norm_num
  linear_combination
    2 * deriv (P n c) p * ode_one n p c -
    deriv (deriv (P n c)) p * ode_zero n p c -
    P n c p * ode_two n p c

end Planar.Cap
