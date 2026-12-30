import Z8BScore
import QSPhi
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {x : ℝ}

theorem G_quad (x : ℝ) : 1-x^2/2 ≤ TG.G x := by
  rw [TG.G]
  linarith only [Real.add_one_le_exp (-(x^2)/2)]

theorem G_quartic (hx : 0 ≤ x) : TG.G x ≤ 1-x^2/2+x^4/8 := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => 1-t^2/2+t^4/8-TG.G t)
      (u*(TG.G u-(1-u^2/2))) u := by
    have h := hasDerivAt_id' u
    convert (((((h.pow 2).div_const 2).const_sub 1).add ((h.pow 4).div_const 8)).sub
      (G_deriv u)) using 1
    norm_num
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt hx (fun u _ => hd u)
  rw [G_zero] at he
  linarith only [he,mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr (G_quad u))) hx]

theorem G_sextic (hx : 0 ≤ x) : 1-x^2/2+x^4/8-x^6/48 ≤ TG.G x := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => TG.G t - (1-t^2/2+t^4/8-t^6/48))
      (u*((1-u^2/2+u^4/8)-TG.G u)) u := by
    have h := hasDerivAt_id' u
    convert (G_deriv u).sub (((((h.pow 2).div_const 2).const_sub 1).add
      ((h.pow 4).div_const 8)).sub ((h.pow 6).div_const 48)) using 1
    norm_num
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt hx (fun u _ => hd u)
  rw [G_zero] at he
  linarith only [he,mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr (G_quartic hu.1))) hx]

def approx (x : ℝ) := x-x^3/6+x^5/40-x^7/336

theorem H_lower (hx : 0 ≤ x) : K/2 + approx x ≤ H x := by
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => H t - approx t)
      (TG.G u-(1-u^2/2+u^4/8-u^6/48)) u := by
    have h := hasDerivAt_id' u
    convert (H_deriv u).sub (((h.sub ((h.pow 3).div_const 6)).add
      ((h.pow 5).div_const 40)).sub ((h.pow 7).div_const 336)) using 1
    norm_num
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt hx (fun u _ => hd u)
  rw [H_zero,show approx 0 = 0 by norm_num [approx]] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr (G_sextic hu.1)) hx]

theorem normal_upper (hx : 0 ≤ x) :
    Phi (-x) ≤ 1/2 - approx x / K := by
  rw [Phi,H_neg]
  have hp := K_pos
  rw [div_le_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [H_lower hx]

end Planar.Z8B
