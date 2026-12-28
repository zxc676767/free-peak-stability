import QSPhi
import QSRaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


open QC

theorem scale (ha : 0 ≤ a) (hb : a ≤ 1) (t : ℝ) :
    |Phi (a*t) - Phi t| ≤ (2+2/TG.K)*(1-a^2) := by
  have h0 : 0 ≤ 1-a^2 := by nlinarith
  rcases le_total (1/2) a with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 2) (a:=2/TG.K)) h0)
    rcases le_total 0 t with ht|ht
    · exact pos_scale h hb ht
    have he := pos_scale h hb (neg_nonneg.mpr ht)
    unfold Phi at he ⊢
    rw [mul_neg,TG.H_neg,TG.H_neg,sub_div,sub_div,sub_sub_sub_cancel_left,abs_sub_comm] at he
    exact he
  have h₁ : |Phi (a*t) - Phi t| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := Phi_bounds (a*t)
    obtain ⟨h₃,h₄⟩ := Phi_bounds t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : 0 ≤ 2/TG.K := div_nonneg (by norm_num) TG.K_pos.le
  nlinarith [mul_nonneg h₂ h0]

theorem centered_error {f : Dimension.Space n → ℝ} (hn : 0 < n) (hf : ND.Law 0 f)
    (hv : 0 < BL.variance f) (hu : 0 < u) (t : ℝ) :
    let a := Real.sqrt (BL.variance f)/Real.sqrt (n:ℝ)
    |cdf f t - Phi (a*t)| ≤ QG.constant/Real.sqrt (n:ℝ) + u/TG.K +
      (1-BL.variance f/n)/u^2 := by
  intro a
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := raw hn hf (mul_pos hp hu) (t*Real.sqrt (BL.variance f))
  have h₁ := (abs_le.mp (QG.gamma_error hn (a*t-u))).1
  have h₂ := (abs_le.mp (QG.gamma_error hn (a*t+u))).2
  have hmul : Real.sqrt (n:ℝ)*(a*t) = t*Real.sqrt (BL.variance f) := by
    unfold a
    field_simp
    ring
  rw [mul_sub,hmul] at h₁
  rw [mul_add,hmul] at h₂
  have he : ((n:ℝ)-BL.variance f)/(Real.sqrt (n:ℝ)*u)^2 = (1-BL.variance f/n)/u^2 := by
    rw [mul_pow,Real.sq_sqrt hn'.le]
    field_simp
  rw [he] at hs
  have hl := Phi_lip (sub_le_self (a*t) hu.le)
  have hr := Phi_lip (le_add_of_nonneg_right (a:=a*t) hu.le)
  rw [sub_sub_cancel] at hl
  rw [add_sub_cancel_left] at hr
  have hv' : 0 < Real.sqrt (BL.variance f) := by positivity
  simp only [cdf,standardized,div_le_iff₀ hv']
  exact abs_le.mpr ⟨by linarith only [h₁,hl,hs.2.1],by linarith only [h₂,hr,hs.2.2]⟩

end Planar.QS
