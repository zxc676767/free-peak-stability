import Z8ESmall
import Z8BBracket
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


open QC

theorem mills_alt (x : ℝ) : mills x = (TG.K - TG.H x) / TG.G x := by
  have hk := TG.K_pos
  have hx := TG.G_pos x
  unfold mills QC.Phi phi
  field_simp

theorem half_mills : mills (1/2) ≤ 0.88 := by
  rw [mills_alt,div_le_iff₀ (TG.G_pos _)]
  have h₁ := Z8B.H_lower (show (0:ℝ) ≤ 1/2 by norm_num)
  have h₂ := Z8B.G_sextic (show (0:ℝ) ≤ 1/2 by norm_num)
  unfold Z8B.approx at h₁
  linarith only [h₁,h₂,Z8B.pi_bracket.2]

theorem one_mills : mills 1 ≤ 0.66 := by
  rw [mills_alt,div_le_iff₀ (TG.G_pos _)]
  have h₁ := Z8B.H_lower (show (0:ℝ) ≤ 1 by norm_num)
  have h₂ := Z8B.G_sextic (show (0:ℝ) ≤ 1 by norm_num)
  unfold Z8B.approx at h₁
  linarith only [h₁,h₂,Z8B.pi_bracket.2]

theorem line_mills (hm : 0 < m) (hc : c^2 ≤ 4*m*(1-m)) (x : ℝ) :
    c-m*x ≤ mills x := by
  let F := fun t : ℝ => TG.K-TG.H t-(c-m*t)*TG.G t
  have hd (t : ℝ) : HasDerivAt F ((m-1+c*t-m*t^2)*TG.G t) t := by
    have hx := (((hasDerivAt_id' t).const_mul m).const_sub c).mul (TG.G_deriv t)
    convert ((TG.H_deriv t).const_sub TG.K).sub hx using 1
    ring
  rw [mills_alt,le_div_iff₀ (TG.G_pos _)]
  have hp (u : ℝ) : 0 ≤ TG.K-TG.H u := by
    have h := (Phi_bounds u).2
    rw [QC.Phi,div_le_iff₀ TG.K_pos,one_mul] at h
    exact sub_nonneg.mpr h
  rcases le_total x (c/m) with he|he
  · obtain ⟨t,_,h⟩ := TZ.mvt he (fun t _ => hd t)
    have hs : m-1+c*t-m*t^2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [sq_nonneg (2*m*t-c),hc]
    have hl := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs (TG.G_pos t).le) (sub_nonneg.mpr he)
    have hu : F (c/m) = TG.K - TG.H (c/m) := by
      simp [F,mul_div_cancel₀ _ hm.ne']
    rw [hu] at h
    rw [← h] at hl
    have hv : 0 ≤ F x := (hp _).trans (sub_nonpos.mp hl)
    exact sub_nonneg.mp hv
  rw [div_le_iff₀ hm] at he
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith))
    (TG.G_pos x).le) (hp x)

theorem half_linear (x : ℝ) : mills (1/2)-mills x ≤ 0.27*x := by
  linarith only [half_mills,line_mills (m:=0.27) (c:=0.88) (by norm_num) (by norm_num) x]

theorem one_linear (x : ℝ) : mills 1-mills x ≤ 0.16*x := by
  linarith only [one_mills,line_mills (m:=0.16) (c:=0.66) (by norm_num) (by norm_num) x]

theorem phi_one : phi 1 ≤ 0.243 := by
  rw [phi,div_le_iff₀ TG.K_pos]
  linarith only [Z8B.G_octic (show (0:ℝ) ≤ 1 by norm_num),Z8B.pi_bracket.1]

theorem scale_density (hx : 0 ≤ x) : x * phi x ≤ 0.243 := by
  have hd (t : ℝ) : HasDerivAt (fun u => u*TG.G u) ((1-t^2)*TG.G t) t := by
    convert (hasDerivAt_id' t).mul (TG.G_deriv t) using 1
    ring
  suffices h : x*TG.G x ≤ TG.G 1 from
    (show x * phi x ≤ phi 1 by rw [phi,phi,←mul_div_assoc]; exact div_le_div_of_nonneg_right h TG.K_pos.le).trans phi_one
  rcases le_total x 1 with e|e
  · obtain ⟨t,ht,h⟩ := TZ.mvt e (fun t _ => hd t)
    have hs := sub_nonneg.mpr (pow_le_one₀ (hx.trans ht.1) ht.2 (n:=2))
    linarith only [h,mul_nonneg (mul_nonneg hs (TG.G_pos t).le) (sub_nonneg.mpr e)]
  obtain ⟨t,ht,h⟩ := TZ.mvt e (fun t _ => hd t)
  have ht' : 1-t^2 ≤ 0 := by nlinarith [ht.1]
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg ht' (TG.G_pos t).le) (sub_nonneg.mpr e)]

open MeasureTheory

theorem mills_slope (x : ℝ) : x*mills x ≤ 1 := by
  rw [mills_alt,← mul_div_assoc,div_le_iff₀ (TG.G_pos _),one_mul,TG.H_tail,
    ← integral_const_mul, ← TG.tail x]
  exact setIntegral_mono_on (TG.G_int.integrableOn.const_mul _) TG.G_first.integrableOn
    measurableSet_Ioi (fun y hy => mul_le_mul_of_nonneg_right (le_of_lt hy) (TG.G_pos _).le)

theorem mills_decr : Antitone mills := by
  have hd (t : ℝ) : HasDerivAt mills (t*mills t-1) t := by
    have h := TG.G_pos t
    rw [show mills = (fun u => (TG.K-TG.H u)/TG.G u) by ext; rw [mills_alt]]
    convert ((TG.H_deriv t).const_sub TG.K).div (TG.G_deriv t) h.ne' using 1
    field_simp
    ring
  intro x y h
  obtain ⟨t,_,he⟩ := TZ.mvt h (fun t _ => hd t)
  exact sub_nonpos.mp (he.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mills_slope _)) (sub_nonneg.mpr h)))

end Planar.Z8E