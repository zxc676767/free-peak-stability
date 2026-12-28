import QGCompare

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


theorem local_error (hb : 0 < b) (hb' : b ≤ 1) (hx : |x| ≤ 1/2) :
    |TZ.E 0 b x - TG.G x| ≤ b := by
  have hl {y : ℝ} (hy : |y| ≤ 1/2) : 1/2 ≤ 1+b*y := by
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hb.le,hb']
  have hp : 0 < 0 + b := by linarith
  have ht : 0 < 1+b*Ref.T 0 x := by
    simp [Ref.T]
    linarith [hl hx]
  obtain ⟨z,hz,he⟩ := TZ.H_error hb hp ht
  have hu := hz.trans hx
  have hv := hl hu
  have hw : 0 < 1+b*z := by linarith
  have hy : b*z^2/(1+b*z) ≤ b := by
    rw [div_le_iff₀ hw]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2]) hb.le
  have hd : |TZ.H 0 b x - (-(x^2)/2)| ≤ b := by
    rw [show TZ.H 0 b x - (-(x^2)/2) = TZ.H 0 b x+x^2/2 by ring,he,abs_mul,
      score_eq hw,abs_of_nonneg (by positivity : 0 ≤ b*z^2/(1+b*z))]
    simpa using mul_le_mul hy (show |x| ≤ 1 by linarith) (abs_nonneg _) hb.le
  rw [TZ.E_exp ht,TG.G,abs_le]
  refine ⟨?_,(exp_lip (TZ.H_nonpos hb hp ht)).trans hd⟩
  have h := exp_lip (show -(x^2)/2 ≤ 0 by nlinarith [sq_nonneg x]) (y:=TZ.H 0 b x)
  rw [abs_sub_comm] at h
  linarith only [h,hd]

theorem point_error (hb : 0 < b) (hb' : b ≤ 1) (x : ℝ) :
    |TZ.E 0 b x - TG.G x| ≤ 2*(x*TZ.E 0 b x-x*TG.G x) +
      (Icc (-(1/2:ℝ)) (1/2)).indicator (fun _ => b) x := by
  by_cases h : x ∈ Icc (-(1/2:ℝ)) (1/2)
  · rw [indicator_of_mem h]
    have he := local_error hb hb' (abs_le.mpr h)
    rw [← mul_sub]
    rcases le_total x 0 with h'|h'
    · exact he.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
        (mul_nonneg_of_nonpos_of_nonpos h' (sub_nonpos.mpr (sign_left hb h')))))
    exact he.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (mul_nonneg h' (sub_nonneg.mpr (sign_right hb h')))))
  rw [indicator_of_not_mem h,add_zero]
  rcases lt_or_ge x (-(1/2:ℝ)) with e|e
  · have he := sub_nonpos.mpr (sign_left hb (show x ≤ 0 by linarith))
    rw [abs_of_nonpos he]
    linarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e.le) he]
  have e' : 1/2 ≤ x := le_of_not_ge fun u => h ⟨e,u⟩
  have he := sub_nonneg.mpr (sign_right hb (show 0 ≤ x by linarith))
  rw [abs_of_nonneg he]
  linarith only [mul_nonneg (sub_nonneg.mpr e') he]

end Planar.QG
