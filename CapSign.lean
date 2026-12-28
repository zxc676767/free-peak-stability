import CapODE
import CapHarmonic
import CapTransfer

/-! The prescribed negative exponent theorem via a first-order linear
differential equation for the determinant, avoiding differentiated
remainders of analytic expansions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Planar.Cap

theorem det_small {n : ℕ} {p : ℝ}
    (hq : deriv (deriv (coeff n (n+1))) p < 0) :
    ∃ δ > 0, ∀ c ∈ Ioo (0:ℝ) δ, Delta.detAt (P n c) p < 0 := by
  have h0 : forcing n p 0 < 0 := by
    rw [forcing_zero]
    exact mul_neg_of_pos_of_neg (by positivity) hq
  obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp
    ((forcing_continuous n p).continuousAt.eventually_lt continuousAt_const h0)
  let D := fun c => Delta.detAt (P n c) p
  let k := -(2*(p+n))
  let F := fun c : ℝ => (1+c)^k * D c
  have hd : Differentiable ℝ D := det_differentiable n p
  have df (c : ℝ) (hc : 0 ≤ c) :
      HasDerivAt F ((1+c)^(k-1)* (forcing n p c * c^n)) c := by
    have hp : 0 < 1+c := by linarith
    have ha := ((hasDerivAt_id' c).const_add 1).rpow_const (p:=k) (Or.inl hp.ne')
    convert ha.mul (hd c).hasDerivAt using 1
    have hpow : (1+c)^k = (1+c)^(k-1)*(1+c) := by
      rw [← Real.rpow_add_one hp.ne',sub_add_cancel]
    rw [hpow]
    have he : (1+c)*deriv D c = 2*(p+n)*D c + forcing n p c * c^n := det_ode n p c
    unfold k
    linear_combination -(1+c)^(-(2*(p+n))-1) * he
  refine ⟨δ,hδ,?_⟩
  intro c hc
  have hanti : StrictAntiOn F (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (df x hx.1).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    have h : forcing n p x < 0 := hg (y:=x) (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]
      exact hx.2.trans hc.2)
    rw [(df x hx.1.le).deriv]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
      (mul_neg_of_neg_of_pos h (pow_pos hx.1 _))
  have hl := hanti (left_mem_Icc.mpr hc.1.le) (right_mem_Icc.mpr hc.1.le) hc.1
  unfold F D at hl
  rw [det_zero,mul_zero] at hl
  exact neg_of_mul_neg_right hl (Real.rpow_nonneg (by linarith [hc.1]) _)

theorem prescribed {s α : ℝ} (hs : 0 < s) (ha : α ∈ Ioo 1 (1+s)) :
    ∀ᶠ n : ℕ in atTop, ∃ c > 0, Module.finrank ℝ (X n) = n ∧
      (∀ y, 0 ≤ density n c s y) ∧ Integrable (density n c s) ∧
      (∫ y, density n c s y) = 1 ∧ Continuous (density n c s) ∧
      HasCompactSupport (density n c s) ∧ (∀ y, density n c s (-y) = density n c s y) ∧
      ConcaveOn ℝ {y | 0 < density n c s y} (fun y => density n c s y ^ s) ∧
      (∀ a < 1+s, 0 < functional n c s a) ∧
      0 < deriv (deriv (fun t => Real.log (functional n c s t))) α := by
  have hp : (1-α)/s ∈ Ioo (-1:ℝ) 0 :=
    ⟨Cubic.exponent_lower hs ha.2, div_neg_of_neg_of_pos (sub_neg.mpr ha.1) hs⟩
  filter_upwards [eventually_ge_atTop 1,coeff_second_eventually_neg hp] with n hn hq
  obtain ⟨δ,hδ,h⟩ := det_small hq
  obtain ⟨c,hc,hc'⟩ := exists_between hδ
  exact witness_of_det hn hs ha.2 ⟨c,hc,h c ⟨hc,hc'⟩⟩

end Planar.Cap
