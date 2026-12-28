import FSHCross
import FSHIntegral

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

open CX

theorem discrepancy (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : (1+s)*l^2 ≤ 2)
    (ht : 0 < 1-slope s l) (he : base s l = (1-slope s l)*T s t) (y : ℝ) :
    max (line s l y - bent s l y) 0 =
      (1-slope s l)*(T s t - min (T s y) (T s t)) := by
  have hu : line s l y ≤ T s l := small_line hs hl hc _
  have h₁ : line s l y - T s y = (1-slope s l)*(T s t - T s y) := by
    rw [line,he]
    ring
  have hm : max (line s l y - bent s l y) 0 = max (line s l y - T s y) 0 := by
    rw [bent]
    rcases le_total (T s y) (T s l) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr hu),
      max_eq_right (sub_nonpos.mpr (hu.trans h))]
  rw [hm,h₁]
  rcases le_total (T s y) (T s t) with h|h
  · rw [min_eq_left h,max_eq_left (mul_nonneg ht.le (sub_nonneg.mpr h))]
  rw [min_eq_right h,sub_self,mul_zero,
    max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h))]

theorem near_eq (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : (1+s)*l^2 ≤ 2) :
    error s l = Real.exp (-((1+s)*l)) * (Real.exp (FSG.G s l)-1) / (1+s) := by
  obtain ⟨t,ht,hp,he,hg⟩ := crossing hs hl hc
  rw [negative hs hl]
  simp_rw [discrepancy hs hl hc hp he]
  rw [integral_const_mul,integral_sub (integrable_const _) (FS.min_int hs t),
    integral_const,measureReal_univ_eq_one,one_smul,FS.min_mean hs ht,mul_sub,← he,base]
  field_simp
  linarith only [hg]

end Planar.FSH

