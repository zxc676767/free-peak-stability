import QLShape
import QLJac

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

theorem scale_band (hD : 0 < D) : scale D '' Ici 0 = band D := by
  ext x
  rw [mem_band hD]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨⟨scale_pos _ _,scale_le hD he⟩,by rw [weight_scale hD];exact Real.exp_pos _⟩
  rintro ⟨⟨hx,hx1⟩,hw⟩
  have hm : weight D x ≤ 1 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hD.le (Real.log_nonpos hx.le hx1))
  refine ⟨-2*Real.log (weight D x),mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos hw.le hm),?_⟩
  rw [scale,latent,show -(-2*Real.log (weight D x))/2 = Real.log (weight D x) by ring,
    Real.exp_log hw,weight,add_sub_cancel_left,mul_div_cancel_left₀ _ hD.ne',Real.exp_log hx]

theorem scale_deriv (D e : ℝ) :
    HasDerivAt (scale D) (-(scale D e * Real.exp (-e/2)/(2*D))) e := by
  have h := (((((hasDerivAt_id' e).neg.div_const 2).exp.sub_const 1).div_const D).exp)
  convert h using 1
  unfold scale latent
  ring

theorem scale_inj (hD : 0 < D) : Function.Injective (scale D) := by
  intro e t h
  have h' := congrArg (weight D) h
  rw [weight_scale hD,weight_scale hD] at h'
  linarith [Real.exp_injective h']

theorem scale_factor (hD : 0 < D) (e : ℝ) :
    ENNReal.ofReal |-(scale D e * Real.exp (-e/2)/(2*D))| *
      ENNReal.ofReal (2*D*weight D (scale D e)/scale D e) = ENNReal.ofReal (Real.exp (-e)) := by
  have hp := scale_pos D e
  rw [weight_scale hD,abs_neg,abs_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = Real.exp (-e/2) * Real.exp (-e/2) := by field_simp; ring
    _ = _ := by rw [← Real.exp_add];congr 1;ring

theorem scale_integral (hD : 0 < D) (f : ℝ → ℝ≥0∞) :
    ∫⁻ e, f (scale D e) ∂CX.noise =
      ∫⁻ x in band D, ENNReal.ofReal (2*D*weight D x/x) * f x := by
  rw [lin_noise,← scale_band hD,jac measurableSet_Ici (f':=fun e =>
    -(scale D e * Real.exp (-e/2)/(2*D))) (fun x _ => scale_deriv D x) (scale_inj hD).injOn]
  exact lintegral_congr fun e => by rw [← mul_assoc,scale_factor hD]

end Planar.QL
