import MTRepresent
import TFBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


def poly (n : ℕ) (y x : ℝ) := ∑ i ∈ Finset.range n, y^i*x^(n-1-i)

theorem poly_scale (n : ℕ) (x y c : ℝ) :
    poly n (c*y) (c*x) = c^(n-1)*poly n y x := by
  unfold poly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : i + (n-1-i) = n-1 := by rw [Finset.mem_range] at hi;omega
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,he]

theorem power_slope (hd : Dom I) (hr : Adm I R) (hn : 0 < n)
    (hx : x ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z) :
    (R z^n - R y^n)/(z^n-y^n) ≤ (R y^n-R x^n)/(y^n-x^n) := by
  have xp := hd.pos _ hx
  have yp := xp.trans hxy
  have hy := hd.lower hz yp hyz.le
  let c := R y / y
  have cp : 0 ≤ c := div_nonneg (hr.nn _ hy) yp.le
  have cy : c*y = R y := div_mul_cancel₀ _ yp.ne'
  have cx : c*x ≤ R x := by
    rw [show c = R y / y from rfl,div_mul_eq_mul_div,div_le_iff₀' yp,mul_comm (R y)]
    exact hr.ratio hd hx hy hxy
  have cz : R z ≤ c*z := by
    rw [show c = R y / y from rfl,div_mul_eq_mul_div,le_div_iff₀' yp,mul_comm (R y)]
    exact hr.ratio hd hy hz hyz
  have h1 : poly n (R z) (R y) ≤ c^(n-1)*poly n z y := by
    rw [← poly_scale,cy]
    unfold poly
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr.nn _ hz) cz _)
      (pow_nonneg (hr.nn _ hy) _)
  have h2 : c^(n-1)*poly n y x ≤ poly n (R y) (R x) := by
    rw [← poly_scale,cy]
    unfold poly
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg cp xp.le) cx _)
      (pow_nonneg (hr.nn _ hy) _)
  have h3 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ poly n a b := by
    intro a b ha hb
    unfold poly
    positivity
  have h4 := (div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)).mp
    (hr.conc.slope_anti_adjacent hx hz hxy hyz)
  rw [div_le_div_iff₀ (sub_pos.mpr (pow_lt_pow_left₀ hyz yp.le hn.ne'))
    (sub_pos.mpr (pow_lt_pow_left₀ hxy xp.le hn.ne'))]
  have hp : ∀ a b : ℝ, a^n-b^n = poly n a b*(a-b) := fun a b => (geom_sum₂_mul a b n).symm
  rw [hp,hp,hp,hp]
  have ey := h3 y x yp.le xp.le
  have ez := h3 z y (yp.trans hyz).le yp.le
  have e := mul_le_mul_of_nonneg_right h4 (mul_nonneg (pow_nonneg cp (n-1)) (mul_nonneg ez ey))
  have ha := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.mpr (hr.mono hy hz hyz.le))
    (mul_nonneg ey (sub_nonneg.mpr hxy.le)))
  have hb := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr (hr.mono hx hy hxy.le))
    (mul_nonneg ez (sub_nonneg.mpr hyz.le)))
  linarith only [ha,hb,e]

end Planar.MT
