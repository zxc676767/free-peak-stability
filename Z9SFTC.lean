import Z9SBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


open QC

theorem first_cont : Continuous first :=
  continuous_iff_continuousAt.mpr (fun u => (first_deriv u).continuousAt)

theorem slope_meas (t : ℝ) : Measurable (Z8E.slope t) :=
  Measurable.ite measurableSet_Iic
    (measurable_const.mul (first_cont.measurable.comp measurable_neg))
    (measurable_const.mul first_cont.measurable).neg

theorem slope_bdd (t : ℝ) : Bounded (Z8E.slope t) := by
  have hh := jump_unit (abs_nonneg t)
  rw [←jump_eq] at hh
  refine ⟨1,fun x => ?_⟩
  rw [Z8E.slope]
  split_ifs with h
  · have hp := sub_nonneg.mpr (Phi_bounds t).2
    rw [abs_of_nonneg (mul_nonneg hp (first_nn _))]
    exact (mul_le_mul_of_nonneg_left (first_decr (neg_le_neg h)) hp).trans
      ((le_max_left _ _).trans hh)
  have hp := (Phi_bounds t).1
  rw [abs_neg,abs_of_nonneg (mul_nonneg hp (first_nn _))]
  exact (mul_le_mul_of_nonneg_left (first_decr (lt_of_not_ge h).le) hp).trans
    ((le_max_right _ _).trans hh)

theorem kernel_bdd (t : ℝ) : Bounded (kernel t) :=
  ⟨kernel t t,fun x => by rw [abs_of_nonneg (kernel_nn _ _)]; exact kernel_max _ _⟩

theorem Bounded.integrable [IsFiniteMeasure P] (hh : Bounded h) (hm : Measurable h) :
    Integrable h P := by
  obtain ⟨C,hc⟩ := hh
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hc x))

theorem Bounded.reflect (hh : Bounded h) : Bounded (fun u => h (-u)) := by
  obtain ⟨C,hc⟩ := hh
  exact ⟨C,fun x => hc _⟩

theorem Bounded.weighted [IsProbabilityMeasure P] (hh : Bounded h)
    (hm : Measurable h) (hi : Integrable (fun x => x) P) :
    Integrable (fun x => x*h x) P := by
  obtain ⟨C,hc⟩ := hh
  apply (hi.norm.mul_const C).mono' (measurable_id.mul hm).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs (h x)]
  exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)

theorem left_slope (h : x ≤ y) (hy : y ≤ t) :
    (∫ s in Ioc x y, Z8E.slope t s) = kernel t y-kernel t x := by
  have hd (s : ℝ) : HasDerivAt (fun u => (1-Phi t)*mills (-u))
      ((1-Phi t)*first (-s)) s := by
    convert ((mills_deriv (-s)).comp s (hasDerivAt_id' s).neg).const_mul (1-Phi t) using 1
    ring
  have hi : Continuous (fun s => (1-Phi t)*first (-s)) :=
    continuous_const.mul (first_cont.comp continuous_neg)
  rw [kernel_left hy,kernel_left (h.trans hy)]
  calc
    _ = ∫ s in Ioc x y, (1-Phi t)*first (-s) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact if_pos (hs.2.trans hy)
    _ = _ := by
      rw [←intervalIntegral.integral_of_le h]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (hi.intervalIntegrable _ _)

theorem right_slope (h : x ≤ y) (hx : t ≤ x) :
    (∫ s in Ioc x y, Z8E.slope t s) = kernel t y-kernel t x := by
  have hd (s : ℝ) : HasDerivAt (fun u => Phi t*mills u) (-(Phi t*first s)) s := by
    convert (mills_deriv s).const_mul (Phi t) using 1
    ring
  have hi : Continuous (fun s => -(Phi t*first s)) := (continuous_const.mul first_cont).neg
  rw [kernel_right hx,kernel_right (hx.trans h)]
  calc
    _ = ∫ s in Ioc x y, -(Phi t*first s) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact if_neg (hx.trans_lt hs.1).not_le
    _ = _ := by
      rw [←intervalIntegral.integral_of_le h]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hd s) (hi.intervalIntegrable _ _)

theorem slope_primitive (t : ℝ) (h : x ≤ y) :
    (∫ s in Ioc x y, Z8E.slope t s) = kernel t y-kernel t x := by
  rcases le_total y t with hy|hy
  · exact left_slope h hy
  rcases le_total t x with hx|hx
  · exact right_slope h hx
  have hi (u v : ℝ) : IntegrableOn (Z8E.slope t) (Ioc u v) volume := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc u v)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    exact (slope_bdd _).integrable (slope_meas _)
  rw [←Ioc_union_Ioc_eq_Ioc hx hy,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi x t) (hi t y),left_slope hx le_rfl,right_slope hy le_rfl]
  ring

theorem reverse_primitive (t : ℝ) (h : x ≤ y) :
    (∫ s in Ioc (-y) (-x), Z8E.slope t (-s)) = kernel t y-kernel t x := by
  rw [←intervalIntegral.integral_of_le (neg_le_neg h),
    intervalIntegral.integral_comp_neg,neg_neg,neg_neg,intervalIntegral.integral_of_le h,
    slope_primitive t h]

end Planar.Z9S