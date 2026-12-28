import JWLimit
import HGBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

theorem cube (ht : 1≤t) (hp : 0≤p) :
    |t-p| ≤ |t^3-p^3| := by
  rw [show t^3-p^3=(t-p)*(t^2+t*p+p^2) by ring,abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  nlinarith only [ht,sq_nonneg (t-1),mul_nonneg (zero_le_one.trans ht) hp,sq_nonneg p]

theorem solve (hu : u∈Ioo (1:ℝ) 2) (hv : v∈Ioo (3:ℝ) 4)
    (ha : |u-p*(τ+u)| ≤ r) (hb : |v-p*(τ+v)| ≤ r)
    (hr : r≤1/32) :
    |τ| ≤ 10*r ∧ 1/2≤p ∧ p≤2 ∧ 1/8 ≤ 1-(τ+u)/(τ+v) := by
  rw [abs_le] at ha hb
  have h₀ : 0≤r := by linarith
  have hd : 1<v-u := by linarith only [hu.2,hv.1]
  have hx : |1-p| ≤ 2*r := by
    apply (le_mul_of_one_le_right (abs_nonneg _) hd.le).trans
    rw [← abs_of_pos (zero_lt_one.trans hd),← abs_mul,abs_le]
    constructor <;> linarith only [ha,hb]
  rw [abs_le] at hx
  have h₁ : 1/2≤p := by linarith
  have ht : |τ|≤10*r := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<1/2)
    refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg τ)).trans ?_
    rw [← abs_of_pos (show 0<p by linarith),← abs_mul,abs_le]
    have he := mul_le_mul_of_nonneg_left hx.2 (zero_lt_one.trans hu.1).le
    have hf := mul_le_mul_of_nonneg_left hx.1 (zero_lt_one.trans hu.1).le
    have hg := mul_le_mul_of_nonneg_right hu.2.le h₀
    constructor <;> linarith only [ha,he,hf,hg]
  refine ⟨ht,h₁,by linarith,?_⟩
  rw [abs_le] at ht
  have hp : 0<τ+v := by linarith only [ht,hv.1,hr]
  rw [show 1-(τ+u)/(τ+v)=(τ+v-(τ+u))/(τ+v) by rw [sub_div,div_self hp.ne'],le_div_iff₀ hp]
  linarith only [ht,hu.2,hv.1,hr]

end Planar.KN
