import JSSign

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem moment_small (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G)
    {i : ℕ} (hi : i≤1) :
    |moment n G i-moment n F i| ≤ weight n F G := by
  have he := diff_mom hs hF hG (hi.trans (by norm_num))
  rw [← he.2,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae he.1.norm (weight_int hs hF hG)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  interval_cases i
  · simp only [pow_zero,abs_one,le_add_iff_nonneg_right,sq_nonneg]
  rw [pow_one]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩

theorem loss_diff (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G)
    (hm : moment n F 0=1) :
    |moment n G 0*(Center.mu n s-avg n G)-(Center.mu n s-avg n F)| ≤
      (Center.mu n s+2)*weight n F G := by
  have hg := mass_pos hG hs
  have hr : moment n G 0*(Center.mu n s-avg n G)-(Center.mu n s-avg n F) =
      (Center.mu n s+1)*(moment n G 0-moment n F 0)-(moment n G 1-moment n F 1) := by
    unfold BP.avg
    rw [hm]
    field_simp
    ring
  have hu := add_pos_of_nonneg_of_pos (V.coeff_aux hs).1 one_pos
  rw [hr]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hu]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (moment_small hs hF hG (by norm_num : 0≤1)) hu.le)
    (moment_small hs hF hG le_rfl)).trans_eq (by ring)

theorem absorb {M Z Y A W R E d' g : ℝ} (hw : 0≤W) (hd : 0≤d) (hd' : d≤1)
    (hm : 0≤M) (he : 0≤Y) (hr : 0<R) (hW : W≤A*Y)
    (hid : Y=E-d'^2+Z*(d^2-g)) (hZ : |Z-1|≤W) (hD : |Z*d-d'|≤(M+2)*W)
    (hs : (2*(M+2)+1)*R*A≤1/2) (ht : d≤R) :
    Y/2 + Z*g ≤ E := by
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hD) hd
  have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hZ) (sq_nonneg d)
  have h₃ := mul_le_mul_of_nonneg_right (show d^2≤d by nlinarith) hw
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul ht hW hw hr.le) (by positivity : (0:ℝ)≤2*(M+2)+1)
  have h₅ := mul_le_mul_of_nonneg_right hs he
  linarith only [h₁,h₂,h₃,h₄,h₅,hid,sq_nonneg (d-d')]

end Planar.JS
