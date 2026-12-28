import QLNoiseBase
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

theorem jac {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf : InjOn f s)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in f '' s, g x = ∫⁻ x in s, ENNReal.ofReal |f' x| * g (f x) := by
  simpa only [ContinuousLinearMap.det_one_smulRight] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x hx => (hf' x hx).hasDerivWithinAt.hasFDerivWithinAt) hf g

theorem lin_noise (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂CX.noise = ∫⁻ x in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-x)) * f x :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _

theorem exp_map : CX.noise.map (fun x => Real.exp (-x)) = unitM := by
  let f := fun x : ℝ => Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (-Real.exp (-x)) x := by
    simpa [mul_neg_one,f] using (hasDerivAt_id' x).neg.exp
  have hi : InjOn f (Ici 0) := fun _ _ _ _ h => neg_injective (Real.exp_injective h)
  have im : f '' (Ici 0) = Ioc 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
    intro hy
    exact ⟨-Real.log y,neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2),
      by simp [f,Real.exp_log hy.1]⟩
  apply Measure.ext_of_lintegral
  intro g hg
  have he : unitM = volume.restrict (f '' (Ici 0)) := by
    rw [im]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [lintegral_map hg (by fun_prop),lin_noise,he,jac measurableSet_Ici
    (f':=fun x => -Real.exp (-x)) (fun x _ => hd x) hi g]
  simp [f,abs_of_pos]

end Planar.QL
