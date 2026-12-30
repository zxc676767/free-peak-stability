import Z8FShift
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}

theorem phi_cont (f : Space n → ℝ) : Continuous (fun t => QC.Phi (argument f t)) :=
  QS.Phi_cont.comp ((continuous_id.sub continuous_const).div_const _)

theorem left_zero (hf : Law 0 f) : left f 0 = 0 := by
  rw [left,law_set hf measurableSet_Iio]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  exact indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from (not_lt.mpr (show x < 0 from hx).le)) _

/-- At and below the endpoint, take the limit in the bound for the continuous
lifted CDF, which vanishes there. This avoids discarding an atom of the input. -/
theorem Check.lower (h : Check) (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (t : ℝ) :
    QC.Phi (argument f t) - QC.cdf f (argument f t) ≤ Z8D.bound (kappa f) := by
  rcases le_or_gt t 0 with ht|ht
  · have hc : Continuous (left f) := (left_eq hf).symm ▸ MT.head_cont (rho_int hf)
    have he : QC.Phi (argument f 0) - left f 0 ≤ Z8D.bound (kappa f) := by
      apply le_of_tendsto (((phi_cont f).sub hc).continuousWithinAt (s:=Ioi 0) (x:=0))
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact h.opposite hn hf hv hu
    rw [left_zero hf,sub_zero] at he
    exact (sub_le_self _ (QC.cdf_bounds hf _).1).trans ((QS.Phi_inc.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right ht _) (Real.sqrt_nonneg _))).trans he)
  have hb := h.opposite hn hf hv ht
  rw [original hv,unlift hf ht]
  exact (sub_le_sub_left (le_add_of_nonneg_right (rho_nn f t)) _).trans hb

/-- The estimate from above at the endpoint only requires monotonicity of the
original distribution function and continuity of the Gaussian one. -/
theorem Check.upper_all (h : Check) (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hk : kappa f ≤ 5/6) (t : ℝ) :
    QC.cdf f (argument f t) - QC.Phi (argument f t) ≤ Z8D.bound (kappa f) := by
  letI := hf.sampling_prob
  rcases le_or_gt 0 t with ht|ht
  · have hc := (continuous_const (y:=QC.cdf f (argument f t))).sub (phi_cont f)
    apply le_of_tendsto (hc.continuousWithinAt (s:=Ioi t) (x:=t))
    filter_upwards [self_mem_nhdsWithin] with u hu
    apply le_trans _ (h.upper hn hf hv hk (ht.trans_lt hu))
    apply sub_le_sub_right
    rw [original hv,original hv]
    exact measureReal_mono (fun x hx => (show information f x ≤ t from hx).trans (show t < u from hu).le)
  have hz : (sampling f) {x | information f x ≤ t} = 0 :=
    measure_mono_null (fun _ hx => not_le_of_gt ((show _ ≤ t from hx).trans_lt ht))
      (ae_iff.mp (info_nn hf))
  rw [original hv,Measure.real,hz,ENNReal.toReal_zero]
  exact (sub_nonpos.mpr (QC.Phi_bounds _).1).trans (by unfold Z8D.bound kappa; positivity)

theorem Check.kol (h : Check) (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hk : kappa f ≤ 5/6) : QC.kol f ≤ Z8D.bound (kappa f) := by
  apply QC.kol_le hf
  intro x
  let t := BL.mean f + x * Real.sqrt (BL.variance f)
  have he : argument f t = x := by
    unfold t
    rw [argument,add_sub_cancel_left,mul_div_cancel_right₀ _
      (Real.sqrt_pos.mpr hv).ne']
  rw [← he,abs_le]
  exact ⟨by linarith only [h.lower hn hf hv t],h.upper_all hn hf hv hk t⟩

/-- Reduction of the intermediate-variance estimate to a scalar inequality on the
moment region. The lift is treated in both directions, including the case of an atom
at zero in the original information distribution. -/
theorem middle (h : Check) (hn : 0 < n) (hf : Law 0 f)
    (hs : 1/Real.sqrt n < BL.variance f/n)
    (hu : BL.variance f/n ≤ 25/36) :
    QC.kol f ≤ 0.53 * (1/Real.sqrt n + (1-BL.variance f/n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : 0 < 1/Real.sqrt n := by positivity
  have hb := hw.trans hs
  have hv : 0 < BL.variance f := (div_pos_iff_of_pos_right hn').mp hb
  have he : BL.variance f/n = BL.variance f*(1/Real.sqrt n)^2 := by
    rw [div_pow,Real.sq_sqrt hn'.le]
    ring
  obtain ⟨hk,hb'⟩ := Z8D.param hv hb hw hs he hu
  apply (h.kol hn hf hv hk.2.le).trans
  apply hb'.trans_eq
  ring

end Planar.Z8F