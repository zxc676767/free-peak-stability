import TZLimit
import TGBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


theorem score_eq (hx : 0 < 1+b*x) :
    TZ.score 0 b x+x = b*x^2/(1+b*x) := by
  simp [TZ.score,Ref.T]; field_simp; ring

theorem log_mono (hb : 0 < b) (hx : 0 < 1+b*x) (h : x ≤ y) :
    TZ.H 0 b x+x^2/2 ≤ TZ.H 0 b y+y^2/2 := by
  have hh : 0 < 1+b*Ref.T 0 x := by simpa [Ref.T] using hx
  have hd (u : ℝ) (hu : u ∈ Icc x y) :
      HasDerivAt (fun t => TZ.H 0 b t+t^2/2) (TZ.score 0 b u+u) u := by
    convert (TZ.H_deriv hb (by simpa using hb : 0 < 0+b)
      (TZ.supported hb hh hu.1)).add (((hasDerivAt_id' u).pow 2).div_const 2) using 1
    norm_num
  obtain ⟨u,hu,e⟩ := TZ.mvt h hd
  apply sub_nonneg.mp
  rw [e,score_eq (hx.trans_le (by gcongr;exact hu.1))]
  exact mul_nonneg (div_nonneg (mul_nonneg hb.le (sq_nonneg _))
    (hx.le.trans (by gcongr;exact hu.1))) (sub_nonneg.mpr h)

theorem sign_left (hb : 0 < b) (hx : x ≤ 0) : TZ.E 0 b x ≤ TG.G x := by
  by_cases h : 0 < 1+b*x
  · rw [TZ.E_exp (by simpa [Ref.T] using h : 0 < 1+b*Ref.T 0 x),TG.G,Real.exp_le_exp]
    have he := log_mono hb h hx
    rw [TZ.H_zero] at he
    linarith
  rw [TZ.E,if_neg (show ¬ 0 < 1+b*Ref.T 0 x by simpa [Ref.T] using h)]
  exact (TG.G_pos _).le

theorem sign_right (hb : 0 < b) (hx : 0 ≤ x) : TG.G x ≤ TZ.E 0 b x := by
  rw [TZ.E_exp (by simp [Ref.T];positivity : 0 < 1+b*Ref.T 0 x),TG.G,Real.exp_le_exp]
  have he := log_mono hb (by simp : 0 < 1+b*0) hx
  rw [TZ.H_zero] at he
  linarith

theorem exp_lip (hx : x ≤ 0) : Real.exp x - Real.exp y ≤ |x-y| := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x) = y by ring] at e
  have he : Real.exp x * (x-y) ≤ |x-y| := by
    have h := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx) (abs_nonneg (x-y))
    rw [one_mul] at h
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans h
  linarith

end Planar.QG
