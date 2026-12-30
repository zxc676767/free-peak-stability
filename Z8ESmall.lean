import Z8ECombine
import Z8BOutside
import Z8BReverse
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


open QC

def phi (x : ℝ) := TG.G x/TG.K
def mills (x : ℝ) := (1-QC.Phi x)/phi x

theorem phi_pos (x : ℝ) : 0 < phi x := div_pos (TG.G_pos _) TG.K_pos

theorem phi_pair (x : ℝ) :
    phi x * (1+x^2/2) ≤ 0.4 := by
  have hk := Z8B.K_low
  rw [phi,TG.G,neg_div,Real.exp_neg, inv_eq_one_div,div_mul_eq_mul_div,
    div_le_iff₀ TG.K_pos,div_mul_eq_mul_div,one_mul,div_le_iff₀ (Real.exp_pos _)]
  have hx := Real.add_one_le_exp (x^2/2)
  linarith only [hx,mul_le_mul_of_nonneg_right hk.le (Real.exp_pos (x^2/2)).le]

theorem mills_lower (hx : 0 ≤ x) :
    (1+x^2/2)*(1.25-x) ≤ mills x := by
  have hu : QC.Phi x ≤ 0.5+0.4*x := by
    have h := QS.Phi_lip hx
    rw [JH.Phi_zero,sub_zero] at h
    have h' : x / TG.K ≤ 0.4*x := by
      rw [div_le_iff₀ TG.K_pos]
      linarith only [mul_le_mul_of_nonneg_left Z8B.K_low.le hx]
    linarith
  rw [mills,le_div_iff₀ (phi_pos _)]
  rcases le_total x 1.25 with h|h
  · linarith only [hu,mul_le_mul_of_nonneg_right (phi_pair x) (sub_nonneg.mpr h)]
  have he : (1+x^2/2)*(1.25-x)*phi x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
      (phi_pos _).le
  exact he.trans (sub_nonneg.mpr (Phi_bounds x).2)

theorem phi_small (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    phi x ≤ 0.4*(1-4*x^2/9) := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+x^2/2 by positivity)
  have h₂ := pow_le_pow_left₀ hx hu 2
  linarith only [phi_pair x,mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)]

/-- A uniform polynomial certificate dispensing with 200 numerical
subintervals in the small negative threshold range. -/
theorem negative_small (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    QC.Phi x*(1-x*mills x)+(36/55)*x*phi x ≤ 0.53 := by
  have h := QS.Phi_lip hx
  rw [JH.Phi_zero,sub_zero] at h
  have h' : x / TG.K ≤ 0.4*x := by
    rw [div_le_iff₀ TG.K_pos]
    linarith only [mul_le_mul_of_nonneg_left Z8B.K_low.le hx]
  have hm : 0 ≤ 1-x*((1+x^2/2)*(1.25-x)) := by
    have g := mul_le_mul
      (show 1+x^2/2 ≤ 1+(1/2:ℝ)^2/2 by linarith [pow_le_pow_left₀ hx hu 2])
      (show 1.25-x ≤ 1.25 by linarith) (by linarith) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left g hx,hu]
  have e := mul_le_mul
    (show QC.Phi x ≤ 0.5+0.4*x by linarith)
    le_rfl hm (show 0 ≤ 0.5+0.4*x by positivity)
  have f := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mills_lower hx) hx) (Phi_bounds x).1
  have g := mul_le_mul_of_nonneg_left (phi_small hx hu) hx
  linarith only [e,f,g,pow_le_pow_left₀ hx hu 5,hu,show 0 ≤ x^3 by positivity]

end Planar.Z8E