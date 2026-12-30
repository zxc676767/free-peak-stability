import Z8EJoin
noncomputable section
open MeasureTheory Filter Set
namespace Planar.Z8L
open QC Z8E
set_option maxHeartbeats 900000

variable {x y t r k d m a b w : ℝ} {n : ℕ}

/-- The indicator Stein kernel and the derivative on its left branch. -/
def kernel (t x : ℝ) := if x ≤ t then (1-Phi t)*mills (-x) else Phi t*mills x
def leftD (t x : ℝ) := (1-Phi t)*first (-x)

theorem kernel_left (h : x ≤ t) : kernel t x = (1-Phi t)*mills (-x) :=
  if_pos h

theorem kernel_top (t : ℝ) : kernel t t = top t :=
  (kernel_left le_rfl).trans (top_left t)

theorem kernel_right (h : t ≤ x) : kernel t x = Phi t*mills x := by
  rcases h.eq_or_lt with he|he
  · rw [he,kernel_top,top_right]
  exact if_neg he.not_le

theorem kernel_base (h : 0 ≤ t) : kernel t 0 = base t := by
  rw [kernel_left h,neg_zero,mills_alt,TG.H_zero,TG.G_zero,base]
  ring

theorem kernel_nn (t x : ℝ) : 0 ≤ kernel t x := by
  rw [kernel]
  split
  · exact mul_nonneg (sub_nonneg.mpr (Phi_bounds _).2) (mills_nn _)
  exact mul_nonneg (Phi_bounds _).1 (mills_nn _)

theorem leftD_nn (t x : ℝ) : 0 ≤ leftD t x :=
  mul_nonneg (sub_nonneg.mpr (Phi_bounds _).2) (first_nn _)

theorem leftD_mono (t : ℝ) : Monotone (leftD t) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (first_decr (neg_le_neg h))
    (sub_nonneg.mpr (Phi_bounds _).2)

theorem kernel_decr (h : t ≤ x) (he : x ≤ y) : kernel t y ≤ kernel t x := by
  rw [kernel_right h,kernel_right (h.trans he)]
  exact mul_le_mul_of_nonneg_left (mills_decr he) (Phi_bounds _).1

theorem kernel_max (t x : ℝ) : kernel t x ≤ kernel t t := by
  rcases le_total x t with h|h
  · rw [kernel_left h,kernel_left le_rfl]
    exact mul_le_mul_of_nonneg_left (mills_decr (neg_le_neg h))
      (sub_nonneg.mpr (Phi_bounds _).2)
  exact kernel_decr le_rfl h

theorem kernel_meas (t : ℝ) : Measurable (kernel t) := by
  have hm : Measurable mills := mills_decr.measurable
  exact Measurable.ite measurableSet_Iic
    (measurable_const.mul (hm.comp measurable_neg)) (measurable_const.mul hm)

theorem kernel_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hx : Integrable X μ) (t : ℝ) :
    Integrable (fun u => kernel t (X u)) μ := by
  apply (integrable_const (kernel t t)).mono'
    ((kernel_meas t).comp_aemeasurable hx.aemeasurable).aestronglyMeasurable
  filter_upwards with u
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (kernel_nn t (X u))]
  exact kernel_max _ _

theorem left_mvt (h : x ≤ y) (hy : y ≤ t) :
    leftD t x*(y-x) ≤ kernel t y-kernel t x ∧
    kernel t y-kernel t x ≤ leftD t y*(y-x) := by
  obtain ⟨u,hu,he⟩ := TZ.mvt (neg_le_neg h) (fun u _ => mills_deriv u)
  rw [kernel_left (h.trans hy),kernel_left hy,←mul_sub]
  have h₀ : mills (-y)-mills (-x) = first u*(y-x) := by linarith only [he]
  rw [h₀,←mul_assoc]
  have he₁ := first_decr hu.2
  have he₂ := first_decr hu.1
  have hp := sub_nonneg.mpr (Phi_bounds t).2
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₁ hp) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₂ hp) (sub_nonneg.mpr h)⟩

theorem support (hx : x ≤ t) (hy : y ≤ t) :
    kernel t y+leftD t y*(x-y) ≤ kernel t x := by
  rcases le_total x y with h|h
  · linarith only [(left_mvt h hy).2]
  linarith only [(left_mvt h hx).1]

theorem max_slope (t : ℝ) (h : x ≤ y) :
    kernel t y-kernel t x ≤ leftD t t*(y-x) := by
  rcases le_total y t with hy|hy
  · exact (left_mvt h hy).2.trans
      (mul_le_mul_of_nonneg_right (leftD_mono t hy) (sub_nonneg.mpr h))
  rcases le_total x t with hx|hx
  · linarith only [kernel_max t y,(left_mvt hx le_rfl).2,
      mul_nonneg (leftD_nn t t) (sub_nonneg.mpr hy)]
  exact (sub_nonpos.mpr (kernel_decr hx h)).trans
    (mul_nonneg (leftD_nn _ _) (sub_nonneg.mpr h))

end Planar.Z8L