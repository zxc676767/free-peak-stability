import Z8LPaired
noncomputable section
open MeasureTheory Filter Set
namespace Planar.Z8L
open QC Z8E
set_option maxHeartbeats 900000

variable {x y t r k d m a b w : ℝ} {n : ℕ}

theorem slope_equation (t x : ℝ) :
    Z8E.slope t x-x*kernel t x = (if x ≤ t then 1 else 0)-Phi t := by
  unfold Z8E.slope kernel first
  split <;> ring

theorem continuity_second : Continuous second :=
  continuous_iff_continuousAt.mpr (fun u => (second_deriv u).continuousAt)

theorem reg_int (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (regular t) μ := by
  have hm : Measurable (regular t) := Measurable.ite measurableSet_Iic
    (measurable_const.mul (continuity_second.measurable.comp measurable_neg))
    (measurable_const.mul continuity_second.measurable)
  apply (integrable_const (second (-t)+second t)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (regular_nn t x),regular]
  split_ifs with h
  · exact ((mul_le_of_le_one_left (second_nn _) (sub_le_self _ (Phi_bounds _).1)).trans
      (second_decr (neg_le_neg h))).trans (le_add_of_nonneg_right (second_nn _))
  exact ((mul_le_of_le_one_left (second_nn _) (Phi_bounds _).2).trans
    (second_decr (lt_of_not_ge h).le)).trans (le_add_of_nonneg_left (second_nn _))

theorem int_left (h : x ≤ y) (hy : y ≤ t) :
    (∫ s in Ioc x y, regular t s) = leftD t y-leftD t x := by
  have hd (s : ℝ) : HasDerivAt (leftD t) ((1-Phi t)*second (-s)) s := by
    convert ((first_deriv (-s)).comp s (hasDerivAt_id' s).neg).const_mul (1-Phi t) using 1
    ring
  have hi : Continuous (fun s => (1-Phi t)*second (-s)) :=
    continuous_const.mul (continuity_second.comp continuous_neg)
  calc
    _ = ∫ s in Ioc x y, (1-Phi t)*second (-s) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact if_pos (hs.2.trans hy)
    _ = _ := by
      rw [←intervalIntegral.integral_of_le h]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (hi.intervalIntegrable _ _)

theorem int_right (h : x ≤ y) (hx : t ≤ x) :
    (∫ s in Ioc x y, regular t s) = -(Phi t*first y) + Phi t*first x := by
  have hd (s : ℝ) : HasDerivAt (fun u => -(Phi t*first u)) (Phi t*second s) s := by
    convert ((first_deriv s).const_mul (Phi t)).neg using 1
    ring
  have hi : Continuous (fun s => Phi t*second s) := continuous_const.mul continuity_second
  calc
    _ = ∫ s in Ioc x y, Phi t*second s := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact if_neg (hx.trans_lt hs.1).not_le
    _ = _ := by
      rw [←intervalIntegral.integral_of_le h,←sub_neg_eq_add]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (hi.intervalIntegrable _ _)

theorem jump_one (t : ℝ) : leftD t t+Phi t*first t = 1 := by
  have h := slope_equation t t
  rw [if_pos le_rfl,kernel_top,Z8E.slope,if_pos le_rfl] at h
  unfold leftD
  rw [show Phi t*first t = Phi t-t*top t by
    rw [first,←top_right]; ring]
  linarith only [h]

/-- The half-open interval keeps the left derivative at the kink.
An atom at x=t counts, an atom at y=t does not. -/
theorem jump_integral (t : ℝ) (h : x ≤ y) :
    Z8E.slope t x-Z8E.slope t y+(∫ s in Ioc x y, regular t s) =
      if x ≤ t ∧ t < y then 1 else 0 := by
  by_cases hx : x ≤ t
  · by_cases hy : y ≤ t
    · rw [int_left h hy,Z8E.slope,Z8E.slope,if_pos hx,if_pos hy,if_neg (fun he => he.2.not_le hy)]
      unfold leftD
      ring
    have hi (u v : ℝ) : IntegrableOn (regular t) (Ioc u v) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Ioc u v)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      exact reg_int _ _
    have ht := lt_of_not_ge hy
    rw [←Ioc_union_Ioc_eq_Ioc hx ht.le,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi x t) (hi t y),int_left hx le_rfl,int_right ht.le le_rfl,
      Z8E.slope,Z8E.slope,if_pos hx,if_neg hy,if_pos ⟨hx,ht⟩]
    have hj := jump_one t
    unfold leftD at *
    linarith only [hj]
  have hy : ¬ y ≤ t := fun he => hx (h.trans he)
  rw [int_right h (lt_of_not_ge hx).le,Z8E.slope,Z8E.slope,if_neg hx,if_neg hy,if_neg (fun he => hx he.1)]
  ring

end Planar.Z8L