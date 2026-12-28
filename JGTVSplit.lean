import JGTVSlice

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem split_height {p : ℝ → ℝ} {A : ℝ} (hd : 0 ≤ d) (hi : Integrable p)
    (he : ∀ y < -d, p y = 0) (hb : ∀ y ∈ Ioo (-d) 0, p y ≤ A*Real.exp (-y)) :
    (∫ y, p y) ≤ A*(Real.exp d-1) + ∫ y in Ioi 0, p y := by
  have h : -d ≤ 0 := neg_nonpos.mpr hd
  have hj := integral_add_compl (measurableSet_Iic (a:=-d)) hi
  have hz : (∫ y in Iio (-d), p y) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iio (g:=fun _ => 0) (fun y hy => he y hy),
      integral_zero]
  rw [compl_Iic,integral_Iic_eq_integral_Iio,hz,zero_add,
    ← Ioc_union_Ioi_eq_Ioi h,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hi.integrableOn hi.integrableOn] at hj
  rw [← hj]
  refine add_le_add_right ?_ _
  have hi' := integrableOn_exp_neg_Ioi (-d)
  have h₁ := setIntegral_mono_on (hi.integrableOn (s:=Ioo (-d) 0))
    ((hi'.mono_set Ioo_subset_Ioi_self).const_mul A) measurableSet_Ioo hb
  rw [← integral_Ioc_eq_integral_Ioo,integral_const_mul,← integral_Ioc_eq_integral_Ioo] at h₁
  have h₂ : (∫ y in Ioc (-d) 0, Real.exp (-y)) + (∫ y in Ioi (0:ℝ), Real.exp (-y)) =
      ∫ y in Ioi (-d), Real.exp (-y) := by
    exact (setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi'.mono_set Ioc_subset_Ioi_self) (integrableOn_exp_neg_Ioi 0)).symm.trans
      (by rw [Ioc_union_Ioi_eq_Ioi h])
  rw [integral_exp_neg_Ioi,integral_exp_neg_Ioi,neg_neg,neg_zero,Real.exp_zero] at h₂
  rwa [eq_sub_of_add_eq h₂] at h₁

end Planar.JGTV
