import TZBase

/-! Tangent control on the whole positive support. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TZ
open Ref
variable {a b x y z : ℝ}

theorem mvt {f g : ℝ → ℝ} (he : x ≤ y) (hd : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) :
    ∃ z ∈ Icc x y, f y - f x = g z * (y-x) := by
  rcases he.eq_or_lt with rfl|he
  · exact ⟨_,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨z,hz,hh⟩ := exists_hasDerivAt_eq_slope f g he
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_pos.mpr he).ne').mp hh).symm⟩

theorem mvt_zero {f g : ℝ → ℝ}
    (hd : ∀ t, min 0 x ≤ t → HasDerivAt f (g t) t) :
    ∃ z, |z| ≤ |x| ∧ f x - f 0 = g z * x := by
  rcases le_total 0 x with hx|hx
  · obtain ⟨z,⟨hz,hz'⟩,hh⟩ := mvt hx (fun t ht => hd t ((min_le_left _ _).trans ht.1))
    exact ⟨z,by rwa [abs_of_nonneg hz,abs_of_nonneg hx],by simpa using hh⟩
  obtain ⟨z,⟨hz,hz'⟩,hh⟩ := mvt hx (fun t ht => hd t ((min_le_right _ _).trans ht.1))
  refine ⟨z,?_,?_⟩
  · rwa [abs_of_nonpos hz',abs_of_nonpos hx,neg_le_neg_iff]
  linarith only [hh]

theorem T_mvt (a x : ℝ) :
    ∃ z, |z| ≤ |x| ∧ T a x = Real.exp (-a*z)*x := by
  obtain ⟨z,hz,hh⟩ := mvt_zero (x:=x) (g:=fun t => Real.exp (-a*t)) (fun t _ => T_deriv a t)
  exact ⟨z,hz,by simpa only [T_zero,sub_zero] using hh⟩

theorem H_tangent (hb : 0 < b) (hp : 0 < a+b)
    (hx : 0 < 1+b*T a x) (hy : 0 < 1+b*T a y) :
    H a b y ≤ H a b x + score a b x * (y-x) := by
  rcases le_total x y with he|he
  · obtain ⟨z,hz,hh⟩ := mvt he (fun _ ht => H_deriv hb hp (supported hb hx ht.1))
    have hv := score_anti hx (supported hb hx hz.1) hz.1
    linarith only [hh,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr he)]
  obtain ⟨z,hz,hh⟩ := mvt he (fun _ ht => H_deriv hb hp (supported hb hy ht.1))
  have hv := score_anti (supported hb hy hz.1) hx hz.2
  linarith only [hh,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr he)]

theorem H_nonpos (hb : 0 < b) (hp : 0 < a+b) (hx : 0 < 1+b*T a x) : H a b x ≤ 0 := by
  simpa using H_tangent hb hp (x:=0) (by simp [T_zero]) hx

theorem E_le_one (hb : 0 < b) (h : 0 < a+b) (x : ℝ) : E a b x ≤ 1 := by
  by_cases hx : 0 < 1+b*T a x
  · rw [E_exp hx]
    exact Real.exp_le_one_iff.mpr (H_nonpos hb h hx)
  rw [E,if_neg hx]
  exact zero_le_one

theorem envelope (hb : 0 < b) (hp : 0 < a+b)
    (h₁ : 0 < 1+b*T a 1) (h₂ : 0 < 1+b*T a (-1))
    (h₃ : score a b 1 ≤ -(1/2)) (h₄ : 1/2 ≤ score a b (-1))
    (x : ℝ) : E a b x ≤ Real.exp (1-|x|/2) := by
  by_cases hx : 0 < 1+b*T a x
  · rw [E_exp hx,Real.exp_le_exp]
    rcases le_total x (-1) with h|h
    · rw [abs_of_nonpos (by linarith : x ≤ 0)]
      linarith only [H_tangent hb hp h₂ hx,H_nonpos hb hp h₂,
        mul_le_mul_of_nonpos_right h₄ (sub_nonpos.mpr h)]
    rcases le_total 1 x with e|e
    · rw [abs_of_nonneg (by linarith : 0 ≤ x)]
      linarith only [H_tangent hb hp h₁ hx,H_nonpos hb hp h₁,
        mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr e)]
    linarith only [H_nonpos hb hp hx,abs_le.mpr ⟨h,e⟩]
  rw [E,if_neg hx]
  exact (Real.exp_pos _).le

end Planar.TZ
