import Z9RSlope
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}

namespace Profile
variable (h : Profile f R)
include h

theorem w_meas : Measurable (weight f R) := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a:=(0:ℝ)))
  · have he : (Ioi 0).restrict (weight f R) =
        (fun x : Ioi (0:ℝ) => shape R n x) := by
      ext x
      exact if_pos (show (0:ℝ) < x from x.2)
    rw [he]
    have h₁ : Measurable (fun x : Ioi (0:ℝ) => R x) := h.cont.restrict.measurable
    have h₂ : Antitone (fun x : Ioi (0:ℝ) => D R x) := fun _ _ => h.D_mono (by exact Subtype.property _) (by exact Subtype.property _)
    exact ((measurable_subtype_coe.neg.exp).mul
      (measurable_const.mul (h₁.pow_const _))).mul h₂.measurable
  have he : ((Ioi 0)ᶜ : Set ℝ).restrict (weight f R) =
      fun x : ((Ioi (0:ℝ))ᶜ : Set ℝ) => if (x:ℝ) = 0 then (original f).real {0} else 0 := by
    ext x
    exact if_neg (show ¬(0:ℝ) < x from x.2)
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const measurable_const

theorem w_int (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (weight f R) volume a b := by
  have hs : uIcc a b ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hab]
    exact fun _ hx => ha.trans_le hx.1
  have hd : AntitoneOn (D R) (uIcc a b) :=
    fun _ hx _ hy => h.D_mono (hs hx) (hs hy)
  have hc : ContinuousOn (fun x => Real.exp (-x)*((n:ℝ)*R x^(n-1))) (uIcc a b) :=
    (Real.continuous_exp.comp_continuousOn continuousOn_id.neg).mul (continuousOn_const.mul ((h.cont.mono hs).pow _))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hd.intervalIntegrable.mul_continuousOn hc)).congr_fun _ measurableSet_Ioc
  intro x hx
  rw [weight,if_pos (ha.trans hx.1),shape,mul_comm]

theorem cdf_deriv (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) :
    HasDerivWithinAt (fun x => Z8F.left f x + Z8F.rho f x) (weight f R t) (Ioi t) t := by
  have he : HasDerivWithinAt (Z8F.rho f)
      (Real.exp (-t)*(-1)*(R t)^n + Real.exp (-t)*((n:ℝ)*R t^(n-1)*D R t)) (Ioi t) t := by
    have hd := ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt (s:=Ioi t)).mul
      ((h.D_deriv ht).pow n)
    exact hd.congr (fun x hx => h.identity x (ht.trans hx)) (h.identity t ht)
  convert (Z8F.left_deriv hn hf ht).hasDerivWithinAt.add he using 1
  rw [weight,if_pos ht,shape,h.identity t ht]
  ring

theorem integral_Ioc (hn : 0 < n) (hf : Law 0 f) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc a b, weight f R t) =
      (Z8F.left f b + Z8F.rho f b) - (Z8F.left f a + Z8F.rho f a) := by
  rw [←intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f:=fun x => Z8F.left f x + Z8F.rho f x) hab ?_
    (fun x hx => h.cdf_deriv hn hf (ha.trans hx.1)) (h.w_int ha hab)
  intro x hx
  have hx' := ha.trans_le hx.1
  exact ((Z8F.left_deriv hn hf hx').continuousAt.add (Z8F.rho_cont hn hf hx')).continuousWithinAt

end Profile
end Planar.Z9R
