import JSMom
import JSBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem Cross.sign (h : Cross s u v F G) (n : ℕ) (hx : 0<x) :
    |diff n F G x| * |q u v x|=diff n F G x*q u v x := by
  rw [← abs_mul,abs_of_nonneg]
  unfold diff q
  have hf := h.first.pos _ hx
  have hg := h.second.pos _ hx
  rcases lt_or_ge x u with h₁|h₁
  · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (pow_le_pow_left₀ hf.le (h.below hx h₁) _)))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁.le)
       (sub_nonpos.mpr (h₁.trans h.right).le))
  rcases le_or_gt x v with h₂|h₂
  · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (pow_le_pow_left₀ hg.le (h.middle h₁ h₂) _)))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) (sub_nonpos.mpr h₂))
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (pow_le_pow_left₀ hf.le (h.above h₂) _)))
    (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le))

structure Roots (n : ℕ) (s u v : ℝ) : Prop where
  lo : 0<u
  hi : u<v
  sum : u+v=2*(Center.mu n s+1)
  prod : u*v=(Center.mu n s+1)^2-(sigma2 n s+1)

theorem roots_exist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) : ∃ u v, Roots n s u v := by
  have hr : 0<sigma2 n s+1 := by unfold sigma2;positivity
  have hmu := (V.coeff_aux hs).1
  have he := Real.sq_sqrt hr.le
  have hp := Real.sqrt_pos.mpr hr
  have ht : 0<(Center.mu n s+1)^2-(sigma2 n s+1) :=
    by
      by_contra! he
      exact not_le.mpr (V.coeff_pos hn hs) (div_nonpos_of_nonpos_of_nonneg he
        (mul_nonneg (by positivity) (mass_pos (T_arc s) hs).le))
  refine ⟨(Center.mu n s+1)-Real.sqrt (sigma2 n s+1),
    (Center.mu n s+1)+Real.sqrt (sigma2 n s+1),?_,?_,?_,?_⟩
  · nlinarith only [he,hmu,ht,hp]
  · linarith only [hp]
  · ring
  · linarith only [he]

theorem quad_mom (h : Roots n s u v) (ha : 0<moment n F 0) :
    moment n F 2-(u+v)*moment n F 1+u*v*moment n F 0 =
    moment n F 0 * ((Center.mu n s - avg n F)^2-(sigma2 n s-BP.var n F)) := by
  rw [h.sum,h.prod,BP.var,BP.avg]
  field_simp
  ring

theorem identity (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (he : Cross s u v F G) (hm : moment n F 0=1) :
    delta n u v F G = (sigma2 n s-BP.var n F) - (Center.mu n s-avg n F)^2 +
       moment n G 0*((Center.mu n s-avg n G)^2-(sigma2 n s-BP.var n G)) := by
  unfold delta
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (fun x => |diff n F G x| * |q u v x|) (fun x => diff n F G x*q u v x)
      (Ioi 0) from fun _ hx => he.sign n hx),
    (diff_quad hs he.first he.second u v).2,quad_mom h (mass_pos he.second hs),
    quad_mom h (mass_pos he.first hs),hm]
  ring

end Planar.JS
