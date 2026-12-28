import HWGamma

noncomputable section
open Set Real
namespace Planar.Warp
variable {x y z c t : ℝ}
def upper (x : ℝ) :=
  (∑ m ∈ Finset.range 11, (x/4) ^ m / (m.factorial:ℝ)) +
      (x/4) ^ 11 * ((11:ℝ) + 1) / ((Nat.factorial 11:ℝ) * 11)

theorem exp_cert (hx : 0 ≤ x) (hu : x ≤ 4) : exp x ≤ upper x ^ 4 := by
  calc
    exp x = exp (x/4)^4 := by rw [← etest,show 4*(x/4)=x by ring]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le
      (Real.exp_bound' (x := x/4) (by linarith) (by linarith) (by decide : 0 < 11)) _

theorem below3 (hx : 0 < x) (ht : tail3 x = 3*(1-c))
    (hy : 0 < y) (hy4 : y ≤ 4)
    (h1 : 3*(1-c)*upper y ^ 4 < 6 + 6*y + 3*y^2 + y^3) (hc : c < 1)
    (h2 : t*(6 + 6*y + 3*y^2 + y^3) < (1-c)*y^3) :
    t < mass3 x := by
  have hg : tail3 x < tail3 y := by
    rw [ht,tail3,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_cert hy.le hy4)
      (by linarith : 0 ≤ 3*(1-c))) h1
  have he : y < x := lt_of_not_ge fun h =>
    (not_le.mpr hg) (tail3_anti hx.le hy.le h)
  set P := 6 + 6*y + 3*y^2 + y^3
  change t*P < _ at h2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ P by unfold P; positivity)
  apply lt_of_lt_of_le h2
  have hu : 1-c = (6+6*x+3*x^2+x^3)*exp (-x)/3 := by rw [← tail3,ht]; ring
  rw [hu,mass3]
  unfold P
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le) (exp_pos (-x)).le)
    (show 0 ≤ 2*(x^2+x*y+y^2)+2*x*y*(x+y)+x^2*y^2 by positivity)
  linarith only [h0]

theorem below2 (hx : 0 < x) (ht : tail2 x = 1-c)
    (hy : 0 < y) (hy4 : y ≤ 4)
    (h1 : (1-c)*upper y ^ 4 < 2 + 2*y + y^2) (hc : c < 1)
    (h2 : t*(2 + 2*y + y^2) < (1-c)*y^2) :
    t < mass2 x := by
  have hg : tail2 x < tail2 y := by
    rw [ht,tail2,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_cert hy.le hy4)
      (by linarith : 0 ≤ 1-c)) h1
  have he : y < x := lt_of_not_ge fun h =>
    (not_le.mpr hg) (tail2_anti hx.le hy.le h)
  set P := 2 + 2*y + y^2
  change t*P < _ at h2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ P by unfold P; positivity)
  apply lt_of_lt_of_le h2
  rw [← ht,mass2,tail2]
  unfold P
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le) (exp_pos (-x)).le)
    (show 0 ≤ x+y+x*y by positivity)
  linarith only [h0]
end Planar.Warp
