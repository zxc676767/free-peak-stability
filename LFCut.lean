import LFPenalty
import LBHelpers

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

theorem pen_nn (hs : 0 < 1+2*s) (hB : 0 < B) (hD : 0 < D) (hL : 0 ≤ L)
    (γ r : ℝ) (ht : 0 < t) : 0 ≤ pen B D L γ s r t := by
  have hp := pdf_nn s ht
  have hj := J1_pos hs
  have hx := JW.pdf_nn 0 ht.le
  unfold pen
  split <;> positivity

theorem small_cut (hs : 0 < 1+2*s) (hc : c ∈ Icc (-1:ℝ) 1)
    (hB : 0 < B) (hD : 0 < D) (hL : 0 ≤ L) (hg : 0 < γ) (ht : 0 < t)
    (hd : |d| ≤ B) (hl : |v| ≤ r*(L/γ)) (he : r*T s t ≤ D*γ) :
    pdf s t * charge c (d-T s t*v) ≤ pen B D L γ s r t := by
  have htp := T_pos s ht
  have hp := pdf_nn s ht
  have hj := J1_pos hs
  have hx := JW.pdf_nn 0 ht.le
  have hv : |d-T s t*v| ≤ B+D*L := by
    have h := abs_sub d (T s t*v)
    rw [abs_mul,abs_of_pos htp] at h
    refine h.trans (add_le_add hd ((mul_le_mul_of_nonneg_left hl htp.le).trans ?_))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hg]
    nlinarith only [mul_le_mul_of_nonneg_right he hL]
  have hq := (charge_le hc (d-T s t*v)).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hq hp).trans ?_
  rw [mul_comm,pen]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · rw [one_mul];exact le_add_of_nonneg_right (by positivity)
  next h =>
    have hh : T s t ≤ D*Real.sqrt γ := by
      apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hg)
      have hu := mul_le_mul_of_nonneg_right (le_of_not_ge h) htp.le
      linarith only [hu,he,congrArg (D*·) (Real.sq_sqrt hg.le)]
    rw [zero_mul,zero_add,pdf,show JW.pdf 0 t=Real.exp (-t) by simp [JW.pdf]]
    rw [div_mul_eq_mul_div,mul_comm (D*_)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) hj.le
end Planar.LB.Patch
