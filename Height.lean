import Layer
import Core

/-! Transfer of the planar level law to the normalized moment of order q-1.
The integrable majorant follows from the exact difference of two integrable
weights. In particular the proof also covers negative moment orders. -/

noncomputable section
open MeasureTheory Set
namespace Planar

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

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem height_kernel_at_level
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2)
    (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x, heightKernel q t x ∂ν) =
    (2/q) * ((q*t^(q-1))*cdfL μ t) - (1/(q+1)) * (((q+1)*t^q)*(cdfL μ t)^2) := by
  have hfun : heightKernel q t = (Iio t).indicator (fun _ : ℝ => t ^ (q-2)) := by
    ext x
    simp only [heightKernel, indicator, mem_Iio]
  have hc : ν.real (Iio t) = 1 - (1 - t * cdfL μ t)^2 := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, measureReal_univ_eq_one, he t ht]
  have hpow1 : t^(q-1) = t^(q-2)*t := by
    rw [← Real.rpow_add_one ht.1.ne', show q-2+1 = q-1 by ring]
  have hpow2 : t^q = t^(q-1)*t := by
    rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
  rw [hfun, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, hc, hpow2, hpow1]
  have hq1 : 0 < q+1 := by linarith
  field_simp
  ring

private theorem height_raw (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2)
    (hq : 0 < q) :
    Integrable (fun x : ℝ => x^(q-1)) ν ∧
    (∫ x, x^(q-1) ∂ν) = 1 + (1-q) * ((2/q) * rho q (cdfL μ) -
      (1/(q+1)) * piM q (fun t => (cdfL μ t)^2)) := by
  have hn := nice_mem (cdfL_measurable μ) (fun t _ => cdfL_mem μ t)
  have hA := (hn.ir hq).const_mul (2/q)
  have hB := (hn.sq.ip hq).const_mul (1/(q+1))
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
    · apply (hA.sub hB).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      simp only [Pi.sub_apply]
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
      _ = ∫ t, (2/q) * ((q*t^(q-1))*cdfL μ t) -
          (1/(q+1)) * (((q+1)*t^q)*(cdfL μ t)^2) ∂unitM := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact height_kernel_at_level he hq ht
      _ = _ := by
        rw [integral_sub hA hB, integral_const_mul, integral_const_mul]
        rfl

theorem height_integrable (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2)
    (hq : 0 < q) : Integrable (fun x : ℝ => x^(q-1)) ν :=
  (height_raw hv he hq).1

theorem height_moment (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2)
    (hq : 0 < q) :
    q*(q+1)/2*(∫ x, x^(q-1) ∂ν) =
      1 - (1-q)*momR μ q - q*(1-q)*(momH μ q + minMoment μ q/2) := by
  have hz : piM q (fun t => (cdfL μ t)^2) = momW μ q + (rho q (cdfL μ))^2 := by
    linarith only [layer_W hs hq]
  rw [(height_raw hv he hq).2, hz, layer_R hs hq, momW]
  have hq1 : 0 < q+1 := by linarith
  field_simp
  ring

end Planar
