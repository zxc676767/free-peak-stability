import Core
import Cut

/-! Exact nonnegative decomposition (8.7) for bounded profiles on the open unit interval.
All integrals below are real Bochner integrals. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar
variable {q x : ℝ} {f g : ℝ → ℝ}

def back (x t : ℝ) := max (x / t - 1) 0
def contact (q x : ℝ) (f : ℝ → ℝ) :=
  piM q (fun t => back x t * f t)

theorem sharp_pos (hq : 0 < q) : 0 < sharpC q := by
  have hx := (xi_mem hq).1
  unfold sharpC
  positivity

theorem hinge_back (x t : ℝ) : hinge x t - 1 + x / t = back x t := by
  unfold hinge back
  rcases le_total (x / t) 1 with h | h
  · rw [max_eq_left (by linarith : 0 ≤ 1 - x / t), max_eq_right (by linarith : x/t - 1 ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 1 - x / t ≤ 0), max_eq_left (by linarith : 0 ≤ x/t - 1)]
    ring

theorem contact_eval (hq : 0 < q) (hx : 0 ≤ x) (hf : Nice f) :
    Integrable (fun t : ℝ => ((q+1)*t^q)*(back x t*f t)) unitM ∧
    contact q x f = piM q (fun t => hinge x t*f t) - piM q f + x*(q+1)/q * rho q f := by
  let d := x*(q+1)/q
  let a := fun t : ℝ => ((q+1)*t^q)*(hinge x t*f t)
  let b := fun t : ℝ => ((q+1)*t^q)*f t
  let c := fun t : ℝ => (q*t^(q-1))*f t
  have ia : Integrable a unitM := ((nice_hinge hx).mul hf).ip hq
  have ib : Integrable b unitM := hf.ip hq
  have ic : Integrable c unitM := hf.ir hq
  have he : (fun t : ℝ => ((q+1)*t^q)*(back x t*f t)) =ᵐ[unitM]
      (fun t => a t - b t + d * c t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
    dsimp only [a,b,c,d]
    rw [← hinge_back, Real.rpow_sub_one ht.1.ne']
    have ht' := ht.1.ne'
    field_simp
    ring
  refine ⟨((ia.sub ib).add (ic.const_mul d)).congr he.symm, ?_⟩
  unfold contact piM
  rw [integral_congr_ae he, integral_add (show Integrable (fun t => a t - b t) unitM from ia.sub ib) (ic.const_mul d)]
  simp only [Pi.sub_apply, integral_sub ia ib, integral_const_mul]
  rfl

theorem contact_nonneg (hq : 0 < q) (hx : 0 ≤ x) (hf : Nice f)
    (h0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ f t) :
    0 ≤ contact q x f ∧ (contact q x f = 0 ↔ ∀ᵐ t ∂unitM, back x t * f t = 0) := by
  have ht : ∀ᵐ t ∂unitM, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have pos : 0 ≤ᵐ[unitM] (fun t : ℝ => ((q+1)*t^q)*(back x t * f t)) := by
    filter_upwards [ht] with t h
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h.1.le _))
      (mul_nonneg (le_max_right _ _) (h0 t h))
  refine ⟨integral_nonneg_of_ae pos, ?_⟩
  unfold contact piM
  rw [integral_eq_zero_iff_of_nonneg_ae pos (contact_eval hq hx hf).1]
  constructor
  · intro he
    filter_upwards [he,ht] with t e th
    have h : 0 < t := th.1
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  · intro he
    filter_upwards [he] with t e
    simp [e]

theorem hsq (hq : 0 < q) (hx : 0 ≤ x) :
    piM q (fun t => hinge x t ^ 2) =
      piM q (hinge x) - x*(q+1)/q * rho q (hinge x) := by
  have he := (contact_eval hq hx (nice_hinge hx)).2
  have h : contact q x (hinge x) = 0 := by
    apply (contact_nonneg hq hx (nice_hinge hx) (fun t _ => le_max_right _ _)).2.mpr
    filter_upwards with t
    unfold hinge back
    rcases le_total (x / t) 1 with hl|hl
    · rw [max_eq_right (by linarith : x/t - 1 ≤ 0), zero_mul]
    · rw [max_eq_right (by linarith : 1 - x/t ≤ 0), mul_zero]
  simp only [pow_two]
  linarith

theorem pi_sq_sub (hq : 0 < q) (hf : Nice f) (hg : Nice g) (l : ℝ) :
    piM q (fun t => (f t - l*g t)^2) =
      piM q (fun t => f t ^ 2) - 2*l*piM q (fun t => g t*f t) +
        l^2*piM q (fun t => g t^2) := by
  have h : (fun t => (f t - l*g t)^2) =
      (fun t => (f t^2 - 2*l*(g t*f t)) - (-(l^2))*(g t^2)) := by funext; ring
  have i := (nice_const (2*l)).mul (hg.mul hf)
  rw [h, pi_sub hq (hf.sq.sub i) ((nice_const (-(l^2))).mul hg.sq),
    pi_sub hq hf.sq i, pi_mul, pi_mul]
  ring

theorem pi_center (hq : 0 < q) (hf : Nice f) (m : ℝ) :
    piM q (fun t => (f t - m)^2) = piM q (fun t => f t^2) - 2*m*piM q f + m^2 := by
  simpa only [mul_one, one_mul, one_pow, piM_one hq] using pi_sq_sub hq hf nice_one m

end Planar
