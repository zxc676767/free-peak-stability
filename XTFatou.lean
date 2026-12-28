import FGReference
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref

/-- Fatou in lower-bound form. The integrable minorant may be signed and
    no a priori bound is imposed on the limiting integrals. -/
theorem fatou {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hi : ∀ᶠ j in atTop, Integrable (F j) μ)
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂μ, 0≤F j y) (hg : Integrable G μ)
    (h : ∀ᵐ y ∂μ, ∀ r : ℝ, r<G y → ∀ᶠ j in atTop, r≤F j y) :
    ∀ r : ℝ, r<(∫ y, G y ∂μ) → ∀ᶠ j in atTop, r≤∫ y, F j y ∂μ := by
  intro r hr
  by_cases hn : r<0
  · filter_upwards [hp] with j hj
    exact hn.le.trans (integral_nonneg_of_ae hj)
  let L := fun y => max (G y) 0
  have hl : Integrable L μ := hg.sup (integrable_zero _ _ _)
  have h₀ : r < ∫ y, L y ∂μ := hr.trans_le (integral_mono hg hl fun _ => le_max_left _ _)
  let H := fun j y => if Integrable (F j) μ then ENNReal.ofReal (F j y) else 0
  have hm (j) : AEMeasurable (H j) μ := by
    by_cases hj : Integrable (F j) μ
    · simpa only [H,if_pos hj] using hj.aemeasurable.ennreal_ofReal
    simp only [H,if_neg hj]
    exact aemeasurable_const
  have hh : ENNReal.ofReal (∫ y, L y ∂μ) ≤ ∫⁻ y, liminf (fun j => H j y) atTop ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hl (Eventually.of_forall fun _ => le_max_right _ _)]
    apply lintegral_mono_ae
    filter_upwards [h] with y hy
    refine (le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr fun a ha => ?_
    have ha' : a.toReal < G y := (lt_max_iff.mp (ENNReal.toReal_lt_of_lt_ofReal ha)).resolve_right
      (not_lt.mpr ENNReal.toReal_nonneg)
    filter_upwards [hi,hy _ ha'] with j hj hy'
    rw [show H j y=ENNReal.ofReal (F j y) by simp [H,hj]]
    exact (ENNReal.ofReal_toReal ha.ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hy')
  have hl' := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hn)).mpr h₀).trans_le
    (hh.trans (lintegral_liminf_le' hm))
  filter_upwards [eventually_lt_of_lt_liminf hl',hi,hp] with j hj hj' hj''
  have he : (∫⁻ y, H j y ∂μ) = ENNReal.ofReal (∫ y, F j y ∂μ) := by
    simp only [H,if_pos hj',ofReal_integral_eq_lintegral_ofReal hj' hj'']
  rw [he] at hj
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hn)).mp hj).le

end Planar.XT
