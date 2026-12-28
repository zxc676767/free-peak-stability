import HISlice
import HGTwo
import HBFamily

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HI
open Dimension ND Ref BP BL PR
variable {n m : ℕ} {s c t u v a b r y y' : ℝ} {f g : Space n → ℝ}

open HG
theorem separation {f g : Space (m+2) → ℝ}
    (hf : Law s f) (hg : Law s g) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (he : BL.mean g = Center.mu (m+2) s) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hbox : ∀ y>0, level f y = HB.box (m+1) c (T s y)) :
    coeff m s*c * (M f*Real.exp (-4)) ≤ 4*tv f g := by
  obtain ⟨y,hy,hr,h₁⟩ := good hf.M_eq.1 hf hg 1
  obtain ⟨y',hy',_,h₂⟩ := good hf.M_eq.1 hf hg 3
  norm_num at h₁ h₂ hy hy'
  have hp := hf.M_eq.1
  have h₀ := two hf hg hs he hc hc' hbox hy hy' hr
  have hu := mul_le_mul_of_nonneg_right h₀ (mul_pos hp (Real.exp_pos (-4))).le
  rw [add_mul] at hu
  have h₃ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show (-4:ℝ) ≤ -2 by norm_num)) hp.le)
      (delta_nn (slice f (M f) y) (slice g (M f) y))).trans h₁
  exact hu.trans ((add_le_add h₃ h₂).trans_eq (by ring))

def ob (m : ℕ) (s : ℝ) := coeff m s * ((1/HB.mass (m+1) s 1)*Real.exp (-4))/4

theorem ob_pos (hs : 0 < 1+((m+2:ℕ):ℝ)*s) : 0 < ob m s :=
  div_pos (mul_pos (coeff_pos _ _) (mul_pos (one_div_pos.mpr
    (HB.mass_pos hs zero_le_one)) (Real.exp_pos _))) (by norm_num)

theorem lower (hs : 0 < 1+((m+2:ℕ):ℝ)*s) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ob m s*c ≤ FP.dist s (HB.lawFn (m+1) s c) := by
  obtain ⟨hf,hm,hb⟩ := HB.law hs hc
  refine FP.lower hf (by omega) hs ?_
  intro g hg he
  have hu := separation hf hg hs he hc hc' hb
  rw [hm] at hu
  have hh : HB.mass (m+1) s c ≤ HB.mass (m+1) s 1 := by
    unfold HB.mass
    exact add_le_add_left (mul_le_mul_of_nonneg_right hc'
      (FG.J_pos (smaller hs (by omega))).le) _
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (HB.mass_pos hs hc) hh) (Real.exp_pos (-4)).le)
    (mul_nonneg (coeff_pos m s).le hc)
  unfold ob
  linarith only [hu,h₁]

end Planar.HI
