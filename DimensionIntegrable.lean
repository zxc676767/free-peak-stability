import LogConcavity

/-! A linear left-tail bound gives integrability through all p > -1.
The formula evaluates the correction before forming the improper integral. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Dimension

private def heightKernel (q t x : ℝ) : ℝ :=
  if x < t then t^(q-2) else 0

private theorem height_kernel_at_point {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    x^(q-1) = 1 + (1-q) * ∫ t, heightKernel q t x ∂unitM := by
  by_cases hq : q = 1
  · simp [hq]
  have hset : (fun t => heightKernel q t x) =
      (Ioi x).indicator (fun t : ℝ => t ^ (q-2)) := by
    ext t
    simp only [heightKernel, indicator, mem_Ioi]
  have h0 : (0:ℝ) ∉ uIcc x 1 := by
    rw [uIcc_of_le hx.2]
    exact fun h => not_le_of_gt hx.1 h.1
  have hq' : q - 2 ≠ -1 := by intro e; apply hq; linarith
  unfold unitM
  rw [hset, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hx.1.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2,
    integral_rpow (Or.inr ⟨hq', h0⟩), show q-2+1 = q-1 by ring, Real.one_rpow]
  have hn : q-1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp
  ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℝ}


private theorem height_kernel_at_level {F : ℝ → ℝ}
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * F t))
    (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x, heightKernel q t x ∂ν) =
    (1/q) * ((q*t^(q-1))*F t) := by
  have hfun : heightKernel q t = (Iio t).indicator (fun _ : ℝ => t ^ (q-2)) := by
    ext x
    simp only [heightKernel, indicator, mem_Iio]
  have hc : ν.real (Iio t) = 1 - (1 - t * F t) := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, measureReal_univ_eq_one, he t ht]
  have hpow1 : t^(q-1) = t^(q-2)*t := by
    rw [← Real.rpow_add_one ht.1.ne', show q-2+1 = q-1 by ring]
  rw [hfun, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, hc, hpow1]
  field_simp
  ring

theorem height_raw {F : ℝ → ℝ} (hn : Nice F) (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * F t))
    (hq : 0 < q) :
    Integrable (fun x : ℝ => x^(q-1)) ν ∧
    (∫ x, x^(q-1) ∂ν) = 1 + (1-q) * ((1/q) * rho q (F)) := by
  have hA := (hn.ir hq).const_mul (1/q)
  have hK : Integrable (Function.uncurry (heightKernel q)) (unitM.prod ν) := by
    have hm : Measurable (Function.uncurry (heightKernel q)) := by
      have e : Function.uncurry (heightKernel q) =
          ({z : ℝ × ℝ | z.2 < z.1} : Set (ℝ × ℝ)).indicator
            (fun z => z.1 ^ (q-2)) := by
        ext z
        simp only [heightKernel, Function.uncurry, indicator, mem_setOf_eq]
      rw [e]
      exact (measurable_fst.pow_const _).indicator (measurableSet_lt measurable_snd measurable_fst)
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with t
      have e : (fun x => Function.uncurry (heightKernel q) (t,x)) =
          (Iio t).indicator (fun _ : ℝ => t ^ (q-2)) := by
        ext x
        simp only [heightKernel, Function.uncurry, indicator, mem_Iio]
      rw [e]
      exact (integrable_const _).indicator measurableSet_Iio
    · apply hA.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [← height_kernel_at_level he hq ht]
      apply integral_congr_ae
      filter_upwards with x
      have hpos : 0 ≤ heightKernel q t x := by
        unfold heightKernel
        split
        · exact Real.rpow_nonneg ht.1.le _
        · exact le_rfl
      exact (Real.norm_of_nonneg hpos).symm
  have hj : Integrable (fun x => ∫ t, heightKernel q t x ∂unitM) ν :=
    hK.integral_prod_right
  have eq : (fun x : ℝ => x^(q-1)) =ᵐ[ν]
      (fun x => 1 + (1-q) * ∫ t, heightKernel q t x ∂unitM) := by
    filter_upwards [hv] with x hx
    exact height_kernel_at_point hx q
  constructor
  · exact ((integrable_const (1:ℝ)).add (hj.const_mul (1-q))).congr eq.symm
  · rw [integral_congr_ae eq, integral_add (integrable_const _) (hj.const_mul _),
      integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul,
      ← integral_integral_swap hK]
    congr 2
    calc
      _ = ∫ t, (1/q) * ((q*t^(q-1))*F t) ∂unitM := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact height_kernel_at_level he hq ht
      _ = _ := by
        rw [integral_const_mul]
        rfl


theorem height_regular {C : ℝ} (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Iio t) ≤ C*t)
    {p : ℝ} (hp : -1 < p) : Integrable (fun x : ℝ => x^p) ν := by
  let F := fun t => cdfL ν t / t
  have hn : Nice F := by
    refine ⟨(cdfL_measurable ν).div measurable_id, C,fun t ht => ?_⟩
    rw [abs_of_nonneg (div_nonneg (cdfL_mem ν t).1 ht.1.le)]
    exact (div_le_iff₀ ht.1).mpr (hl t ht)
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ν.real (Ici t) = 1 - t * F t := by
    rw [← compl_Iio,measureReal_compl measurableSet_Iio,measureReal_univ_eq_one]
    simp [F,cdfL,mul_div_cancel₀ _ ht.1.ne']
  simpa only [add_sub_cancel_right] using
    (height_raw hn hv he (show 0 < p+1 by linarith)).1
end Planar.Dimension
