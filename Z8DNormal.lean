import Z8BOutside
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


def stretch (k : ℝ) := Real.sqrt (1+k^2)

theorem stretch_one (k : ℝ) : 1 ≤ stretch k :=
  by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg k) : (1:ℝ) ≤ 1+k^2)

theorem stretch_pos (k : ℝ) : 0 < stretch k :=
  zero_lt_one.trans_le (stretch_one k)

theorem stretch_sq (k : ℝ) : stretch k ^ 2 = 1+k^2 :=
  Real.sq_sqrt (by positivity)

theorem stretchD (k : ℝ) : HasDerivAt stretch (k / stretch k) k := by
  have hi := hasDerivAt_id' k
  have hs := (((hi.pow 2).const_add 1).sqrt (by positivity))
  convert hs using 1
  simp [stretch]
  ring

theorem shiftD (y k : ℝ) : HasDerivAt (fun x => H (x+y*stretch x))
    (TG.G (k+y*stretch k) * (1+y*(k/stretch k))) k :=
  (H_deriv _).comp k ((hasDerivAt_id' k).add ((stretchD k).const_mul y))

theorem derivative_bound (y k : ℝ) :
    TG.G (k+y*stretch k) * (1+y*(k/stretch k)) ≤ 1 := by
  rw [TG.G,neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  apply le_trans _ (Real.add_one_le_exp _)
  have h : y * (k / stretch k) ≤ (k + y*stretch k)^2 / 2 := by
    rcases le_or_gt (y*k) 0 with hs|hs
    · rw [←mul_div_assoc]
      exact (div_nonpos_of_nonpos_of_nonneg hs (stretch_pos k).le).trans (by positivity)
    rw [←mul_div_assoc]
    have ht := (div_le_self hs.le (stretch_one k)).trans
      (le_mul_of_one_le_right hs.le (stretch_one k))
    exact ht.trans (by nlinarith only [sq_nonneg k, sq_nonneg (y * stretch k)])
  linarith only [h]

theorem shift (y : ℝ) (hk : 0 ≤ k) :
    Phi (k+y*stretch k) - Phi y ≤ 2/5*k := by
  obtain ⟨z,_,h⟩ := TZ.mvt hk (fun z _ => shiftD y z)
  simp only [show stretch 0 = 1 by norm_num [stretch],mul_one,zero_add,sub_zero] at h
  rw [Phi,Phi,←sub_div,div_le_iff₀ K_pos,h]
  linarith only [mul_le_mul_of_nonneg_right (derivative_bound y z) hk,
    mul_le_mul_of_nonneg_left Z8B.K_low.le hk]

def bound (k : ℝ) := 53/100*(11/36+5/6*k)

theorem reverse (hk : 0 ≤ k) (hy : Phi y-p ≤ bound 0)
    (h : p ≤ r) : Phi (k+y*stretch k)-r ≤ bound k := by
  have g := shift y hk
  unfold bound at *
  linarith only [g,h,hy,hk]

theorem param (hv : 0 < v) (hb : 0 < b) (hw : 0 < r)
    (hbr : r < b) (he : b = v*r^2) (hb' : b ≤ 25/36) :
    1/Real.sqrt v ∈ Ioo 0 (5/6) ∧ bound (1/Real.sqrt v) ≤ 53/100*(1-b+r) := by
  have h : r = 1/Real.sqrt v * Real.sqrt b := by
    rw [he,Real.sqrt_mul hv.le, Real.sqrt_sq hw.le,←mul_assoc,
      one_div,inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne',one_mul]
  have hs : Real.sqrt b ≤ 5/6 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt hb.le]
    linarith only [hb']
  have ht : 1/Real.sqrt v < Real.sqrt b := by
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg b)
    rw [←h,←pow_two,Real.sq_sqrt hb.le]
    exact hbr
  refine ⟨⟨by positivity,ht.trans_le hs⟩,?_⟩
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  nlinarith only [h,Real.sq_sqrt hb.le,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le),
    hs]

end Planar.Z8D