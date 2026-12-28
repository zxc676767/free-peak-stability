import JWModel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

def charge (x : ℝ) := |x| - bias*x

theorem charge_nn (x : ℝ) : 0 ≤ charge x := by
  unfold charge bias
  linarith only [le_abs_self x,abs_nonneg x]

theorem charge_le (x : ℝ) : charge x ≤ 2*|x| := by
  unfold charge bias
  linarith only [neg_le_abs x,abs_nonneg x]

theorem weighted_id (d l t : ℝ) (ht : 0 < t) :
    pdf 2 t * charge (d-t*l) =
      |d*pdf 2 t-3*l*pdf 3 t| - bias*(d*pdf 2 t-3*l*pdf 3 t) := by
  rw [show d*pdf 2 t-3*l*pdf 3 t = pdf 2 t*(d-t*l) by
    norm_num [pdf,Nat.factorial];ring,abs_mul,abs_of_nonneg (pdf_nn 2 ht.le),charge]
  ring

theorem weighted_price (d l : ℝ) :
    Integrable (fun t => pdf 2 t * charge (d-t*l)) pos ∧
    (∫ t, pdf 2 t * charge (d-t*l) ∂pos) = excess bias d l := by
  have hi (i : ℕ) : Integrable (pdf i) pos := pdf_int i
  have hu := (hi 2).const_mul d
  have hv := (hi 3).const_mul (3*l)
  have hw : Integrable (fun t => d*pdf 2 t - 3*l*pdf 3 t) pos := hu.sub hv
  have he : (fun t => pdf 2 t * charge (d-t*l)) =ᵐ[pos]
      (fun t => |d*pdf 2 t - 3*l*pdf 3 t| - bias*(d*pdf 2 t-3*l*pdf 3 t)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact weighted_id d l t ht
  refine ⟨(hw.abs.sub (hw.const_mul _)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hw.abs (hw.const_mul _),integral_const_mul,
    integral_sub hu hv,integral_const_mul,integral_const_mul,pos,pdf_mass,pdf_mass,
    mul_one,mul_one]
  rfl

def penalty (B D L γ : ℝ) := 2*(B+D*L)*D*γ

theorem small_cut (hL : 0 ≤ L) (hg : 0 < γ) (hD : 0 < D)
    (hd : |d| ≤ B) (ht : 0 < t) (hl : |u| ≤ r*(L/γ)) (he : r*t ≤ D*γ) :
    R 2 r * (pdf 2 t * charge (d-t*u)) ≤ penalty B D L γ * pdf 1 t := by
  have hv : |d-t*u| ≤ B+D*L := by
    have h := abs_sub d (t*u)
    rw [abs_mul,abs_of_pos ht] at h
    refine h.trans (add_le_add hd ((mul_le_mul_of_nonneg_left hl ht.le).trans ?_))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hg]
    nlinarith only [mul_le_mul_of_nonneg_right he hL]
  have hq := (charge_le (d-t*u)).trans (by linarith only [hv] : 2*|d-t*u| ≤ 2*(B+D*L))
  have hb := (abs_nonneg d).trans hd
  have hx := mul_le_mul he hq (charge_nn _) (by positivity)
  have hi : R 2 r * (pdf 2 t * charge (d-t*u)) = r*t * charge (d-t*u)*pdf 1 t := by
    norm_num [R,pdf,Nat.factorial]
    ring
  rw [hi,penalty,show 2*(B+D*L)*D*γ = D*γ*(2*(B+D*L)) by ring]
  exact mul_le_mul_of_nonneg_right hx (pdf_nn 1 ht.le)
end Planar.JW.Patch
