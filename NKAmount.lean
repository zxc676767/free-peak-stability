import NKInter
import NKBalance

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

theorem amount (hu : 0<u) (hC : 0≤C) (ht : 0≤t) (htr : 0≤t+r)
    (hr : 0≤C-r) (hl : C≤k) (hl' : C-r≤k) (d : ℝ) :
    bal (box u ((1+u)*C) t d) (moved u C t r d) ≤ t*|r| + V₀ u*k^2 := by
  have hv := vol_pos hu
  rw [bal_eq _ (moved u C t r d) (compactBox ..) (compactBox ..),sub_le_iff_le_add,max_le_iff]
  have h₀ : 0 ≤ V₀ u*k^2 := mul_nonneg hv.le (sq_nonneg _)
  have h₁ : 0 ≤ V₀ u*(C-r)^2 := mul_nonneg hv.le (sq_nonneg _)
  have h₂ : 0 ≤ V₀ u*C^2 := mul_nonneg hv.le (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hl 2) hv.le
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hl' 2) hv.le
  have hw : volume.real (moved u C t r d) =
      V₀ u*t^2+(1+u)*C*t + V₀ u*C^2-V₀ u*(C-r)^2 := by
    rw [moved,areaBox hu (mul_nonneg (by positivity) hr) htr,V₀]
    ring
  rw [hw,areaBox hu (by positivity) ht]
  rcases le_total 0 r with hp|hp
  · have hcr : 0≤(1+u)*C-r := by linarith only [mul_nonneg hu.le hC,hr]
    rw [inter_right hp,areaBox hu hcr ht,abs_of_nonneg hp]
    constructor <;> linarith only [h₀,h₁,h₃]
  have hcr : 0≤(1+u)*(C-r)+r := by linarith only [mul_nonneg hu.le hr,hC]
  rw [inter_left hp,areaBox hu hcr htr,abs_of_nonpos hp]
  have he : V₀ u*(t+r)^2+((1+u)*(C-r)+r)*(t+r) =
      V₀ u*t^2+(1+u)*C*t + V₀ u*C^2-V₀ u*(C-r)^2+r*(t+r) := by
    rw [V₀];ring
  rw [he]
  constructor <;> linarith only [h₀,h₂,h₄,sq_nonneg r]

def angle (m C : ℝ) := C/(m+C)

theorem angle_ok (hu : 0<u) (hm : 0<m) (hC : 0<C) : Angle u (angle m C) :=
  ⟨hu,div_pos hC (by positivity),sub_pos.mpr ((div_lt_one (by positivity : 0<m+C)).mpr
    (by linarith))⟩

theorem shell_bound (hu : 0<u) (hm : 0<m) (hC : 0<C) (ht : 0<t) :
    let a := angle m C
    bal (box u ((1+u)*C) t (a*t)) (shell (trial u a) (-vec ((1-a)*C)) (t+C)) ≤
      C*(t*|1-t/m|)+ V₀ u*C^2*(1+t/m)^2 := by
  intro a
  have ha := angle_ok hu hm hC
  have hp : 0<m+C := by positivity
  have h₁ : 0 ≤ C-(C-a*(t+C)) := by rw [sub_sub_cancel];exact mul_nonneg ha.ha.le (by positivity)
  have h₂ : 0 ≤ t+(C-a*(t+C)) := by linarith only [mul_pos ha.hb (add_pos ht hC)]
  have h₃ : C≤C*(1+t/m) := le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (by positivity))
  have h₄ : C-(C-a*(t+C))≤C*(1+t/m) := by
    rw [sub_sub_cancel]
    unfold a angle
    field_simp
    rw [div_le_div_iff₀ hp hm]
    linarith only [mul_pos hC (mul_pos ht hC),mul_pos hC (sq_pos_of_pos hm)]
  have h₅ : |C-a*(t+C)| ≤ C*|1-t/m| := by
    have h : C-a*(t+C) = m/(m+C) * (C * (1-t/m)) := by
      unfold a angle
      field_simp
      ring
    rw [h,abs_mul,abs_mul,abs_of_pos hC,abs_of_pos (div_pos hm hp)]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr (by linarith))
  rw [move_trial _ _ _ (add_pos ht hC)]
  refine (amount hu hC.le ht.le h₂ h₁ h₃ h₄ (a*t)).trans ?_
  rw [mul_pow,← mul_assoc (V₀ u),mul_left_comm C t]
  exact add_le_add (mul_le_mul_of_nonneg_left h₅ ht.le) le_rfl

end Planar.NK
