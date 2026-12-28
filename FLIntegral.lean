import FLPrice

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

theorem vertical (hf : Law s f) (hd : 0 < d) (x : Space n) :
    (∫ t in Ioc (0:ℝ) d, TD.strip f (t,x)) = max (f x - M f*Real.exp (-d)) 0 := by
  rcases lt_or_ge (f x) (M f*Real.exp (-d)) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h.le)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact if_neg (not_le_of_gt (h.trans_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg ht.2)) hf.M_eq.1.le)))
  have he := Flat.split (TD.strip_vertical hf x).1 hd.le
  rw [(TD.strip_vertical hf x).2] at he
  have hv : (∫ t in Ioi d, TD.strip f (t,x)) = M f * Real.exp (-d) := by
    calc
      _ = ∫ t in Ioi d, M f * Real.exp (-t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        exact if_pos ((mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (show d < t from ht).le)) hf.M_eq.1.le).trans h)
      _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi]
  rw [max_eq_left (sub_nonneg.mpr h),← hv]
  exact eq_sub_of_add_eq he

theorem pressure_lift (hf : Law s f) (hd : 0 < d) :
    pressure f (M f * Real.exp (-d)) = ∫ t in Ioc (0:ℝ) d, V.lift f t := by
  have hi : Integrable (TD.strip f) ((volume.restrict (Ioc (0:ℝ) d)).prod volume) :=
    (TD.strip_prod hf).mono_measure (by
      rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl) le_rfl)
  rw [pressure,← show (fun x => ∫ t in Ioc (0:ℝ) d, TD.strip f (t,x)) =
      fun x => max (f x-M f*Real.exp (-d)) 0 from funext (vertical hf hd),
      ← integral_prod_symm _ hi,integral_prod _ hi]
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ => (TD.strip_horizontal hf t).2

theorem pressure_eq (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean f = Center.mu n s) (hd : 0 < d) :
    pressure f (M f * Real.exp (-d)) = Flat.small n s 0 d := by
  rw [pressure_lift hf hd,Flat.small]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    by rw [V.lift,pow_zero,mul_one,ref_eq hs ht.1,TD.same_lift hf hn hs he ht.1]

theorem level_mass (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean f = Center.mu n s) (hd : 0 < d) :
    (M f * Real.exp (-d)) * volume.real (level f d) = ref n s d := by
  rw [ref_eq hs hd,← TD.same_lift hf hn hs he hd, CX.p,CX.tilt_info hf]
  ring

end Planar.FL

