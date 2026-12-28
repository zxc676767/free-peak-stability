import HGBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

def ratio (a b c t : ℝ) := ((b+c)*(t+b))/((b-a)*(t+c))

theorem ratio_one (ha : 0<a) (hab : a<b) (hc : 0≤c) (ht : 0<t) :
    1 ≤ ratio a b c t := by
  rw [ratio,le_div_iff₀ (mul_pos (sub_pos.mpr hab) (add_pos_of_pos_of_nonneg ht hc))]
  linarith only [mul_pos ha ht,mul_nonneg ha.le hc,mul_nonneg hc ht.le,sq_nonneg b]

theorem ratio_inner (ha : 0<a) (hab : a<b) (hc : 0≤c) (ht : 0<t) (hta : t<a) :
    let r := (b-a)/(b-t)*(t+c)/(a+c)
    0<r ∧ r≤1 ∧ r⁻¹ ≤ ratio a b c t := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr (hta.trans hab)
  have h₃ := ha.trans hab
  intro r
  have hr : 0 < r := by unfold r; positivity
  refine ⟨hr,?_,?_⟩
  · unfold r
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (by positivity : 0≤t+c)
      ((div_le_one h₂).mpr (by linarith only [hta]))).trans (by linarith only [hta])
  unfold r ratio
  rw [inv_div,div_mul_eq_mul_div,div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (by linarith only [hab]) (by linarith only [ht]) h₂.le (by positivity)

theorem ratio_outer (ha : 0<a) (hab : a<b) (hc : 0≤c) (ht : 0<t) (hbt : b<t) :
    let r := (b-a)/(t-a)*(t+c)/(b+c)
    0<r ∧ r≤1 ∧ r⁻¹ ≤ ratio a b c t := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr (hab.trans hbt)
  have h₃ := ha.trans hab
  intro r
  have hr : 0 < r := by unfold r; positivity
  refine ⟨hr,?_,?_⟩
  · unfold r
    rw [div_le_one (by positivity),div_mul_eq_mul_div,div_le_iff₀ h₂]
    linarith only [mul_pos (sub_pos.mpr hbt) (by positivity : 0<a+c)]
  unfold r ratio
  rw [inv_div,div_mul_eq_mul_div,div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [ha,h₃]) (by positivity)

theorem barycentric {x y t : ℝ} (h : x ≠ y) :
    (x-t)/(x-y)*y+(1-(x-t)/(x-y))*x=t := by
  have he := sub_ne_zero.mpr h
  field_simp
  ring

end Planar.HG
