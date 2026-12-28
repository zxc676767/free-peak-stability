import ICZClock
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


def triangle (F : ℝ → ℝ) (y z : ℝ) :=
  if z ≤ y then Real.exp (-y)*F z else 0

theorem triangle_fst (F : ℝ → ℝ) (y : ℝ) :
    (∫ z in Ioi 0, triangle F y z) = ∫ z in Ioc 0 y, Real.exp (-y)*F z := by
  change (∫ z in Ioi 0, (Iic y).indicator (fun z => Real.exp (-y)*F z) z) = _
  rw [setIntegral_indicator measurableSet_Iic]
  rfl

theorem triangle_snd (F : ℝ → ℝ) (hz : 0<z) :
    (∫ y in Ioi 0, triangle F y z) = Real.exp (-z)*F z := by
  change (∫ y in Ioi 0, (Ici z).indicator (fun y => Real.exp (-y)*F z) y) = _
  rw [setIntegral_indicator measurableSet_Ici,inter_eq_self_of_subset_right
    (show Ici z ⊆ Ioi (0:ℝ) from fun _ h => hz.trans_le h),
    integral_Ici_eq_integral_Ioi,integral_mul_const,integral_exp_neg_Ioi]

theorem triangle_int (F : ℝ → ℝ) (hF : Measurable F)
    (hi : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      IntegrableOn (fun z => Real.exp (-y)*F z) (Ioc 0 y))
    (hnorm : IntegrableOn (fun y => ∫ z in Ioc 0 y, |Real.exp (-y)*F z|) (Ioi (0:ℝ))) :
    Integrable (Function.uncurry (triangle F))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (Function.uncurry (triangle F)) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((measurable_fst.neg.exp).mul (hF.comp measurable_snd)) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hi] with y hy
    change Integrable ((Iic y).indicator (fun z => Real.exp (-y)*F z)) (volume.restrict (Ioi 0))
    rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,Measure.restrict_restrict measurableSet_Iic,inter_comm]
    exact hy
  · refine hnorm.congr ?_
    filter_upwards with y
    change _ = ∫ z in Ioi 0, ‖triangle F y z‖
    rw [← show (∫ z in Ioi 0, (Iic y).indicator (fun z => |Real.exp (-y)*F z|) z) =
        ∫ z in Ioc 0 y, |Real.exp (-y)*F z| by
          rw [setIntegral_indicator measurableSet_Iic]; rfl]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z≤y <;> simp [triangle,h,Set.indicator,abs_mul]

theorem ratio_norm (hn : 0<n) (s : ℝ) (φ : ℝ → ℝ) (hy : 0<y) :
    (∫ ξ in Ioc (0:ℝ) 1, ‖kernel n s φ ξ y‖) =
      ∫ z in Ioc 0 y, |Real.exp (-y) * edge n s φ z| := by
  rw [←ratio_image s hy, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (f':=fun z => Real.exp (-s*z) / T s y)
    (fun z _ => ((T_deriv s z).div_const (T s y)).hasDerivWithinAt) (ratio_inj s hy)]
  simp only [Real.norm_eq_abs,←ratio_jac hn s φ hy,smul_eq_mul,abs_mul,abs_abs]

theorem triangle_integral (hn : 0<n) (s : ℝ) {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : Integrable (Function.uncurry (kernel n s φ))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ))))) :
    (∫ ξ in Ioc (0:ℝ) 1, ∫ y in Ioi 0, kernel n s φ ξ y) =
      ∫ z in Ioi 0, Real.exp (-z)*edge n s φ z := by
  have hp := (integrable_prod_iff' hi.aestronglyMeasurable).mp hi
  have hF : Measurable (edge n s φ) := by
    have h := (T_continuous s).measurable
    unfold edge invRad
    fun_prop
  have htri := triangle_int (edge n s φ) hF
    (by
      filter_upwards [hp.1,ae_restrict_mem measurableSet_Ioi] with y hy hy'
      exact ratio_integrable hn s φ hy' hy)
    (hp.2.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact ratio_norm hn s φ hy))
  rw [integral_integral_swap hi]
  refine Eq.trans ?_ ((integral_integral_swap htri).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact (ratio_integral hn s φ hy).trans (triangle_fst _ _).symm
  · exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz => triangle_snd _ hz)

end Planar.ICZ
