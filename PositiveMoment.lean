import PositiveCross

/-! Normalized Mellin transforms of the height law and of the
two-parameter comparison cones. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Pos
def factor (n : ℕ) (q : ℝ) := if n = 1 then q else q*(q+1)/2
def normalized (n : ℕ) (ν : Measure ℝ) (q : ℝ) :=
  factor n q * ∫ x, x^(q-1) ∂ν
def wt (q t : ℝ) := t^(q-2)
def Wt (q : ℝ) (f : ℝ → ℝ) := fun t => wt q t * f t

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q T A : ℝ} {n : ℕ} {D : ℝ → ℝ}

theorem factor_pos (n : ℕ) (hq : 0 < q) : 0 < factor n q := by
  unfold factor
  split <;> positivity

theorem wt_int (ht : 0 < T) (hq : 1 < q) :
    IntegrableOn (wt q) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, wt q t) = T^(q-1)/(q-1) := by
  unfold wt
  have h : -1 < q-2 := by linarith
  refine ⟨(intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr h,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl h),show q-2+1 = q-1 by ring,
    Real.zero_rpow (sub_pos.mpr hq).ne',sub_zero]

theorem wt_step {t : ℝ} (hp : 0 < t) (q : ℝ) :
    wt (q+1) t = wt q t * t := by
  unfold wt
  rw [show q+1-2=q-2+1 by ring,Real.rpow_add_one hp.ne']

theorem cone_int (hn : n = 1 ∨ n = 2) (ht : 0 < T) (A : ℝ) (hq : 1 < q) :
    Integrable (Wt q (cut T (fun t => cone A T t ^ n))) ∧
    (∫ t, Wt q (cut T (fun t => cone A T t ^ n)) t) =
      A^n*T^(q-1)/((q-1)*factor n q) := by
  have hh : Wt q (cut T (fun t => cone A T t ^ n)) =
      (Ioo 0 T).indicator (fun t => wt q t * cone A T t ^ n) := by
    ext t
    exact (indicator_mul_right _ _ _).symm
  rw [hh,integrable_indicator_iff measurableSet_Ioo,integral_indicator measurableSet_Ioo]
  obtain ⟨hi,he⟩ := wt_int ht hq
  obtain ⟨hi',he'⟩ := wt_int ht (show 1 < q+1 by linarith)
  have he1 : T^(q+1-1) = T^(q-1)*T := by
    rw [show q+1-1=q-1+1 by ring,Real.rpow_add_one ht.ne']
  have hq' : 0 < q := by linarith
  have hm := sub_pos.mpr hq
  have hp : 0 < q+1 := by linarith
  rcases hn with rfl|rfl
  · have e : (fun t => wt q t * cone A T t ^ 1) =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t => A * wt q t - (A/T)*wt (q+1) t) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht'
      rw [cone,wt_step ht'.1]
      ring
    refine ⟨((hi.const_mul A).sub (hi'.const_mul (A/T))).congr e.symm,?_⟩
    rw [integral_congr_ae e,integral_sub (hi.const_mul A) (hi'.const_mul (A/T)),
      integral_const_mul,integral_const_mul,he,he',he1]
    simp only [factor,if_true,pow_one,add_sub_cancel_right]
    field_simp
    ring
  · obtain ⟨hi'',he''⟩ := wt_int ht (show 1 < q+1+1 by linarith)
    have he2 : T^(q+1+1-1) = T^(q-1)*T*T := by
      rw [show q+1+1-1=q+1-1+1 by ring,Real.rpow_add_one ht.ne',he1]
    have e : (fun t => wt q t * cone A T t ^ 2) =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t => A^2 * wt q t - (2*A^2/T)*wt (q+1) t + (A^2/T^2)*wt (q+1+1) t) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht'
      rw [cone,wt_step ht'.1 (q+1),wt_step ht'.1 q]
      ring
    have hu : Integrable (fun t => A^2 * wt q t - (2*A^2/T)*wt (q+1) t) (volume.restrict (Ioo 0 T)) :=
      (hi.const_mul (A^2)).sub (hi'.const_mul (2*A^2/T))
    have hv := hi''.const_mul (A^2/T^2)
    refine ⟨(hu.add hv).congr e.symm,?_⟩
    rw [integral_congr_ae e,integral_add hu hv,
      integral_sub (hi.const_mul (A^2)) (hi'.const_mul (2*A^2/T)),
      integral_const_mul,integral_const_mul,integral_const_mul,he,he',he'',he2,he1]
    simp only [factor,show (2:ℕ) ≠ 1 by decide,if_false,add_sub_cancel_right]
    field_simp
    ring

theorem data_int (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t ^ n)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1) (hq : 1 < q) :
    Integrable (Wt q (cut 1 (fun t => D t ^ n))) ∧
    (∫ t, Wt q (cut 1 (fun t => D t ^ n)) t) =
       normalized n ν q / ((q-1)*factor n q) := by
  have hh : Wt q (cut 1 (fun t => D t ^ n)) =
      (Ioo (0:ℝ) 1).indicator (fun t => wt q t * D t ^ n) := by
    ext t
    exact (indicator_mul_right _ _ _).symm
  rw [hh,integrable_indicator_iff measurableSet_Ioo,integral_indicator measurableSet_Ioo]
  let F := fun t : ℝ => ν.real (Ici t)
  have hN : Nice F := nice_mem
    (Antitone.measurable (show Antitone F from fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)))
    (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have hm := sub_pos.mpr hq
  have ed : (fun t => wt q t * D t ^ n) =ᵐ[unitM] fun t => wt q t * F t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    rw [← he t ht]
  refine ⟨?_,?_⟩
  · apply Integrable.congr _ ed.symm
    simpa only [one_mul,wt] using hN.intPow (show -1 < q-2 by linarith) 1
  · rw [integral_congr_ae ed,normalized,
      tail_pow ν (A:=fun x => x) measurable_id (hv.mono fun _ h => ⟨h.1.le,h.2⟩) hm]
    have hf := factor_pos n (show 0 < q by linarith)
    change _ = factor n q * rho (q-1) F / _
    simp only [rho,wt,show q-1-1=q-2 by ring,mul_assoc,integral_const_mul]
    field_simp
    ring

end Planar.Pos
