import TFPair

/-! A single bounded sign function exposes the variation norm at X.
All comparison profiles are tested against that same function. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

def polarity (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

def charge (I : Set ℝ) (n : ℕ) (w X : ℝ → ℝ) (t : ℝ) :=
  polarity (T I n w t-X t) * w t / 2

theorem polarity_eq (x : ℝ) : polarity x * x = |x| := by
  rw [polarity]; split
  · next h => rw [one_mul,abs_of_nonneg h]
  next h => rw [neg_one_mul,abs_of_neg (not_le.mp h)]

theorem polarity_bound (x y : ℝ) : polarity x * y ≤ |y| := by
  rw [polarity]; split
  · rw [one_mul]; exact le_abs_self _
  rw [neg_one_mul]; exact neg_le_abs _

theorem polarity_meas : Measurable polarity :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

namespace Model
variable (h : Model I n w l)
include h

theorem charge_good (hx : Fit I n X) : Good I n (charge I n w X) := by
  have hm := h.dom.isOpen.measurableSet
  have ha := polarity_meas.comp_aemeasurable
    ((h.fit_T.cont.sub hx.cont).aemeasurable (μ:=volume) hm)
  have hh : AEStronglyMeasurable (fun t => (1+t)^n * charge I n w X t)
      (volume.restrict I) := by
    exact ((show Measurable (fun t : ℝ => (1+t)^n) by fun_prop).aestronglyMeasurable.mul
      ((ha.mul (h.wc.aemeasurable hm)).div_const (2:ℝ)).aestronglyMeasurable)
  refine h.wi.abs.mono' hh ?_
  filter_upwards with t
  simp only [charge,Real.norm_eq_abs,abs_mul,abs_div,polarity]
  split <;> simp <;> exact mul_le_mul_of_nonneg_left (half_le_self (abs_nonneg _)) (by positivity)

theorem D_int (hy : Fit I n Y) : IntegrableOn (fun t => |T I n w t-Y t| * w t) I := by
  have hi := (h.T_int.sub (hy.integrable h.dom h.wi)).abs
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  rw [Pi.sub_apply,← sub_mul,abs_mul,abs_of_pos (h.wp _ ht)]

theorem exposed (hx : Fit I n X) (hy : Fit I n Y) :
    mass I (charge I n w X) (T I n w) - mass I (charge I n w X) Y ≤ D I n w Y ∧
    (mass I (charge I n w X) (T I n w) - mass I (charge I n w X) Y = D I n w Y ↔
      ∀ᵐ t ∂volume.restrict I,
        polarity (T I n w t-X t)*(T I n w t-Y t) = |T I n w t-Y t|) := by
  let p := charge I n w X
  let E := fun t => |T I n w t-Y t| * w t / 2 - (T I n w t*p t-Y t*p t)
  have he (t) : E t = (|T I n w t-Y t| -
      polarity (T I n w t-X t)*(T I n w t-Y t))*w t / 2 := by
    unfold E p charge
    ring
  have hp := h.charge_good hx
  have hi := (h.D_int hy).integrable.div_const (2:ℝ)
  have hj := h.fit_T.integrable h.dom hp
  have hk := hy.integrable h.dom hp
  have hei : IntegrableOn E I := hi.sub (hj.sub hk)
  have hn : 0 ≤ᵐ[volume.restrict I] E := by
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    rw [he]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (polarity_bound _ _)) (h.wp _ ht).le)
      (by norm_num)
  have hv : (∫ t in I, E t) = D I n w Y - (mass I p (T I n w)-mass I p Y) := by
    have hs : IntegrableOn (fun t => T I n w t * p t - Y t * p t) I := hj.sub hk
    unfold E p
    unfold p at hs
    rw [integral_sub hi hs,integral_sub hj hk,integral_div]
    rfl
  have hl := integral_nonneg_of_ae hn
  rw [hv] at hl
  refine ⟨sub_nonneg.mp hl,?_⟩
  rw [eq_comm,← sub_eq_zero,← hv,integral_eq_zero_iff_of_nonneg_ae hn hei]
  apply eventually_congr
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  rw [Pi.zero_apply,he,div_eq_zero_iff,mul_eq_zero,or_iff_left (by norm_num : (2:ℝ) ≠ 0),
    or_iff_left (h.wp _ ht).ne',sub_eq_zero,eq_comm]

end Model

end Planar.TF
