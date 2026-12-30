import Z8LKernel
noncomputable section
open MeasureTheory Filter Set
namespace Planar.Z8L
open QC Z8E
set_option maxHeartbeats 900000

variable {x y t r k d m a b w : ℝ} {n : ℕ}

theorem sec_value (ht : 0 < t) :
    sec t*t = kernel t t-kernel t 0 := by
  rw [kernel_top,kernel_base ht.le,sec,div_mul_cancel₀ _ ht.ne']

theorem sec_lower (ht : 0 < t) : leftD t 0 ≤ sec t := by
  apply le_of_mul_le_mul_right _ ht
  rw [sec_value ht]
  simpa using (left_mvt ht.le le_rfl).1

theorem sec_nn (ht : 0 < t) : 0 ≤ sec t := (leftD_nn _ _).trans (sec_lower ht)

theorem chord (ht : 0 < t) (hy : 0 ≤ y) :
    kernel t y ≤ kernel t 0 + sec t*y := by
  rcases le_total y t with h|h
  · apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_left (support ht.le h) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (support le_rfl h) hy,
      congrArg (fun z => y*z) (sec_value ht)]
  linarith only [kernel_max t y,sec_value ht,mul_le_mul_of_nonneg_left h (sec_nn ht)]

/-- Integrating a pointwise estimate against an ordered coupling
eliminates A times the lower coordinate and -B times the upper one. -/
def PairBound (t r k : ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x y : ℝ, x ≤ r → r ≤ y →
    kernel t y-kernel t x ≤ k*(y-x) + A*x - B*y

theorem peak_bound (t r : ℝ) : PairBound t r (leftD t t) := by
  refine ⟨0,0,le_rfl,le_rfl,?_⟩
  intro x y hx hy
  simpa only [zero_mul,add_zero,sub_zero] using max_slope t (hx.trans hy)

theorem sec_bound (ht : 0 < t) (r : ℝ) : PairBound t r (sec t) := by
  rcases le_total r 0 with hr|hr
  · refine ⟨0,0,le_rfl,le_rfl,?_⟩
    intro x y hx hy
    have hx₀ := hx.trans hr
    have h := hx.trans hy
    simp only [zero_mul,add_zero,sub_zero]
    rcases le_total y 0 with he|he
    · exact (left_mvt h (he.trans ht.le)).2.trans
        (mul_le_mul_of_nonneg_right ((leftD_mono t he).trans (sec_lower ht)) (sub_nonneg.mpr h))
    linarith only [chord ht he,support (hx₀.trans ht.le) ht.le,
      mul_le_mul_of_nonpos_right (sec_lower ht) hx₀]
  refine ⟨sec t-leftD t 0,0,sub_nonneg.mpr (sec_lower ht),le_rfl,?_⟩
  intro x y hx hy
  rcases le_total x t with he|he
  · linarith only [chord ht (hr.trans hy),support he ht.le]
  linarith only [kernel_decr he (hx.trans hy),
    mul_nonneg (sec_nn ht) (sub_nonneg.mpr (hx.trans hy)),
    mul_nonneg (sub_nonneg.mpr (sec_lower ht)) (ht.le.trans he)]

theorem line_lower (ht : t < 0) (hk : 0 ≤ k)
    (hl : ∀ a ≥ -t, mills (-t)-mills a ≤ k*a)
    (hx : x ≤ t) (y : ℝ) :
    kernel t y - kernel t x ≤ k*(-x) := by
  refine (sub_le_sub_right (kernel_max t y) (kernel t x)).trans ?_
  rw [kernel_left hx,kernel_left (le_refl t),←mul_sub]
  have hp := sub_nonneg.mpr (Phi_bounds t).2
  exact (mul_le_mul_of_nonneg_left (hl (-x) (neg_le_neg hx)) hp).trans
    (mul_le_of_le_one_left (mul_nonneg hk (neg_nonneg.mpr (hx.trans ht.le)))
      (sub_le_self _ (Phi_bounds t).1))

theorem line_bound (ht : t < 0) (hk : 0 ≤ k)
    (hl : ∀ a ≥ -t, mills (-t)-mills a ≤ k*a) (r : ℝ) : PairBound t r k := by
  rcases le_total r 0 with hr|hr
  · refine ⟨0,k,le_rfl,hk,?_⟩
    intro x y hx hy
    rcases le_total x t with he|he
    · linarith only [line_lower ht hk hl he y]
    linarith only [kernel_decr he (hx.trans hy),mul_nonpos_of_nonneg_of_nonpos hk (hx.trans hr)]
  refine ⟨0,0,le_rfl,le_rfl,?_⟩
  intro x y hx hy
  rcases le_total x t with he|he
  · linarith only [line_lower ht hk hl he y,mul_nonneg hk (hr.trans hy)]
  linarith only [kernel_decr he (hx.trans hy),mul_nonneg hk (sub_nonneg.mpr (hx.trans hy))]

end Planar.Z8L