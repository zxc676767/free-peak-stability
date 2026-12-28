import LBHelpers
import HBInvert

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

def splitE : E ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

theorem split_apply (q : E) : splitE q = (q 0,q 1) := rfl

theorem split_mp : MeasurePreserving splitE :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

theorem closed (u γ t : ℝ) : IsClosed (slice u γ t) := by
  have hd (i : Fin 2) (f : E → ℝ) (hf : Continuous f) :
      IsClosed {q : E | q i ∈ Icc 0 (f q)} :=
    (isClosed_le continuous_const (proj i)).inter (isClosed_le (proj i) hf)
  exact (hd 0 (fun _ => t) continuous_const).inter
    (hd 1 (fun q => t+γ+(u-1)*q 0) (continuous_const.add (continuous_const.mul (proj 0))))

theorem compact (u γ t : ℝ) : IsCompact (slice u γ t) := by
  let D := max t (t+γ+|u-1| * t)
  apply (HB.rect_compact (n:=2) (fun _ => 0) (fun _ => D)).of_isClosed_subset (closed ..)
  rintro q ⟨ha,hb⟩ i
  have h : q 1 ≤ t+γ+|u-1| * t :=
    hb.2.trans (add_le_add le_rfl (mul_le_mul (le_abs_self _) ha.2 ha.1 (abs_nonneg _)))
  fin_cases i
  · exact ⟨ha.1,ha.2.trans (le_max_left _ _)⟩
  · exact ⟨hb.1,h.trans (le_max_right _ _)⟩

def region (u γ t : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 t ∧ q.2 ∈ Icc 0 (t+γ+(u-1)*q.1)}

theorem region_image (u γ t : ℝ) : region u γ t = splitE '' slice u γ t := by
  rw [show slice u γ t = splitE ⁻¹' region u γ t from rfl, image_preimage_eq _ splitE.surjective]

theorem yz (hu : 0 < u) (hγ : 0 ≤ γ) (y : ℝ) :
    (∫ x : ℝ, (region u γ t).indicator (1 : ℝ × ℝ → ℝ) (y,x)) =
      (Icc 0 t).indicator (fun y => t+γ+(u-1)*y) y := by
  by_cases hy : y ∈ Icc 0 t
  · have he : (fun x : ℝ => (region u γ t).indicator (1 : ℝ × ℝ → ℝ) (y,x)) =
        (Icc 0 (t+γ+(u-1)*y)).indicator (1 : ℝ → ℝ) := by
      ext x
      simp [Set.indicator,region,hy,-mem_Icc]
    have hn : 0 ≤ t+γ+(u-1)*y := by
      linarith only [mul_nonneg hu.le hy.1,hy.2,hγ]
    rw [he,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,sub_zero,max_eq_left hn,
      indicator_of_mem hy]
  · simp [indicator,region,hy,-mem_Icc]

theorem area (u γ : ℝ) (ht : 0 ≤ t) :
    (∫ y in Icc 0 t, t+γ+(u-1)*y) = V₀ u*t^2+γ*t := by
  have hd (y : ℝ) : HasDerivAt (fun x : ℝ => (t+γ)*x+(u-1)*x^2/2) (t+γ+(u-1)*y) y := by
    convert ((hasDerivAt_id' y).const_mul (t+γ)).add
      ((((hasDerivAt_id' y).pow 2).const_mul (u-1)).div_const 2) using 1
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun y : ℝ => t+γ+(u-1)*y) by fun_prop).intervalIntegrable _ _)]
  unfold V₀
  ring

theorem slice_volume (hu : 0<u) (hγ : 0≤γ) (ht : 0≤t) :
    volume.real (slice u γ t) = V₀ u*t^2+γ*t := by
  have hm : MeasurableSet (region u γ t) := by
    rw [region_image]
    exact splitE.measurableSet_image.mpr (closed ..).measurableSet
  have hf : volume (region u γ t) ≠ ∞ := by
    rw [← split_mp.measure_preimage hm.nullMeasurableSet]
    exact (compact ..).measure_lt_top.ne
  let g := (region u γ t).indicator (1 : ℝ × ℝ → ℝ)
  have hi : Integrable g (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const.mpr (Or.inr hf.lt_top))
  have he : volume.real (slice u γ t) = volume.real (region u γ t) :=
    split_mp.measureReal_preimage hm.nullMeasurableSet
  rw [he,← integral_indicator_one hm]
  change (∫ q, g q ∂volume.prod volume) = _
  rw [integral_prod _ hi,← area u γ ht,← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (Eventually.of_forall (yz hu hγ))

theorem vol_pos (hu : 0<u) : 0 < V₀ u := by unfold V₀; positivity

end Planar.LB
