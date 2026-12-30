import Z9SMoment
import Z9SFTC
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


theorem push_test (hf : Law 0 f) (b t : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    test (sampling f) (fun z => g (scaled f b z)) t =
      test (law f b) g t := by
  have hh : Measurable (fun x => Z8E.slope t (g x)-g x*kernel t (g x)) :=
    ((slope_meas _).comp hg).sub (hg.mul ((kernel_meas _).comp hg))
  rw [test,test,law,integral_map (scaled_meas hf _).aemeasurable hh.aestronglyMeasurable]

theorem diff_direction [IsFiniteMeasure ρ] (t : ℝ) :
    directed ρ Prod.fst Prod.snd t = ∫ z, kernel t z.2-kernel t z.1 ∂ρ := by
  obtain ⟨c,hc⟩ := kernel_bdd t
  have hi {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
      Integrable (fun z => kernel t (g z)) ρ := by
    apply (integrable_const c).mono' ((kernel_meas t).comp hg).aestronglyMeasurable
    exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hc _)
  rw [directed,integral_sub (hi measurable_snd) (hi measurable_fst)]

theorem diff_reverse [IsFiniteMeasure ρ] (t : ℝ) :
    directed ρ (fun z => -z.2) (fun z => -z.1) t =
      -(∫ z, kernel t (-z.2)-kernel t (-z.1) ∂ρ) := by
  obtain ⟨c,hc⟩ := kernel_bdd t
  have hi {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
      Integrable (fun z => kernel t (g z)) ρ := by
    apply (integrable_const c).mono' ((kernel_meas t).comp hg).aestronglyMeasurable
    exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hc _)
  rw [directed,integral_sub (hi measurable_snd.neg) (hi measurable_fst.neg)]
  ring

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Marginals.original (H : Marginals P Q b w m ν ρ) (hp : Primitive Q ν m)
    (hi : Integrable (fun x => x) P) (hw : 0 < w) (t : ℝ) :
    test P (fun x => x) t =
      directed ρ Prod.fst Prod.snd t + w*(m*∫ z, Z8L.gain t z ∂ν) := by
  letI := H.finite
  have h₁ := H.correction _ (kernel_meas t) (kernel_bdd t)
  have h₂ := H.correction _ (slope_meas t) (slope_bdd t)
  have h₃ := H.covar _ (kernel_meas t) (kernel_bdd t)
  have he := (hp _ ((slope_bdd t).integrable (slope_meas t))).2
  have hv : gapInterval (Z8E.slope t) =ᵐ[ν] fun z => kernel t (-z.1)-kernel t (-z.2) :=
    H.order.mono (fun _ hz => slope_primitive t (neg_le_neg hz))
  rw [integral_congr_ae hv,h₁] at he
  rw [←he] at h₃
  have hd : (∫ z, Z8L.gain t z ∂ν) = -(∫ z, Z8E.slope t (-z.1)-Z8E.slope t (-z.2) ∂ν) := by
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    rw [Z8L.gain,neg_sub]
  rw [test,integral_sub ((slope_bdd t).integrable (slope_meas t))
    ((kernel_bdd t).weighted (kernel_meas t) hi),diff_direction,h₃,hd]
  linarith only [(eq_div_iff hw.ne').mp h₂]

theorem Marginals.reversed (H : Marginals P Q b w m ν ρ) (hp : Primitive Q ν m)
    (hi : Integrable (fun x => x) P) (hw : 0 < w) (t : ℝ) :
    test P (fun x => -x) t =
      directed ρ (fun z => -z.2) (fun z => -z.1) t +
        w*(m*∫ z, Z8E.slope t z.2-Z8E.slope t z.1 ∂ν) := by
  letI := H.finite
  have hk : Measurable (fun x => kernel t (-x)) := (kernel_meas _).comp measurable_neg
  have hs : Measurable (fun x => Z8E.slope t (-x)) := (slope_meas _).comp measurable_neg
  have h₁ := H.correction _ hk (kernel_bdd t).reflect
  have h₂ := H.correction _ hs (slope_bdd t).reflect
  have h₃ := H.covar _ hk (kernel_bdd t).reflect
  have he := (hp _ ((slope_bdd t).reflect.integrable hs)).2
  have hv : gapInterval (fun x => Z8E.slope t (-x)) =ᵐ[ν] fun z =>
      kernel t z.2-kernel t z.1 :=
    H.order.mono (fun _ hz => reverse_primitive t hz)
  simp only [neg_neg] at h₁ h₂
  have hd (g : ℝ → ℝ) :
      (∫ z, g z.2-g z.1 ∂ν) = -(∫ z, g z.1-g z.2 ∂ν) := by
    rw [←integral_neg]
    exact integral_congr_ae (Eventually.of_forall (fun z => (neg_sub _ _).symm))
  rw [integral_congr_ae hv,hd,mul_neg,h₁] at he
  have h₄ := (kernel_bdd t).reflect.weighted hk hi
  rw [test,diff_reverse,h₃,hd]
  simp only [neg_mul, sub_neg_eq_add]
  rw [integral_add ((slope_bdd t).reflect.integrable hs) h₄]
  linarith only [he,(eq_div_iff hw.ne').mp h₂]

end Planar.Z9S