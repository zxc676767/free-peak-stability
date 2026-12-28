import LRJacobian

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise InnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

/-- A quadratic pointwise loss under the Jacobian implies an L¹ bound. -/
theorem integral_bound (hC : IsCompact C) (hv : volume.real C ≤ 2)
    {f g : Space n → ℝ} (hi : IntegrableOn f C) (hn : ∀ x, 0 ≤ g x)
    (he : ∀ᵐ x, g x + (f x)^2 / 2 ≤ 1)
    (hj : (1:ℝ≥0∞) ≤ ∫⁻ x in C, ENNReal.ofReal (g x)) :
    (∫ x in C, f x) ≤ 2*Real.sqrt (volume.real C - 1) := by
  let t := (∫ x in C, f x)/2
  let a := 1 + t^2/2
  let w := fun x => a - t*f x
  have hc : IntegrableOn (fun _ : Space n => a) C := integrableOn_const.mpr
    (Or.inr hC.measure_lt_top)
  have hw : IntegrableOn w C := hc.integrable.sub (hi.integrable.const_mul t)
  have hle : g ≤ᵐ[volume.restrict C] w := by
    apply ae_restrict_of_ae
    filter_upwards [he] with x h
    change g x ≤ a - t*f x
    unfold a
    linarith only [h,sq_nonneg (f x - t)]
  have hp : 0 ≤ᵐ[volume.restrict C] w :=
    (show 0 ≤ᵐ[volume.restrict C] g from Eventually.of_forall hn).trans hle
  have hb : 1 ≤ ∫ x in C, w x := by
    rw [← ENNReal.one_le_ofReal,ofReal_integral_eq_lintegral_ofReal hw.integrable hp]
    exact hj.trans (lintegral_mono_ae (hle.mono (fun x h => ENNReal.ofReal_le_ofReal h)))
  unfold w at hb
  rw [integral_sub hc.integrable (hi.integrable.const_mul t),setIntegral_const,
    smul_eq_mul,integral_const_mul] at hb
  have ht : t^2 ≤ volume.real C - 1 := by
    unfold a at hb
    have h : (∫ x in C, f x) = 2*t := by unfold t;ring
    rw [h] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right hv (sq_nonneg t)]
  have h := Real.le_sqrt_of_sq_le ht
  change (∫ x in C, f x)/2 ≤ _ at h
  linarith only [h]

end Planar.LR
