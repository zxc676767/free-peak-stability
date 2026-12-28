import OKWedge
import NKBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {e : ℝ}

def blade (u γ e d : ℝ) := LB.slice u (γ*d) 1 ∩ {x : E | γ*e*x 1 ≤ x 0}

theorem blade_solid (hu : 0<u) (hg : 0≤γ) (he : 0≤e) (hd : 0≤d)
    (h : γ*e*(1+u) ≤ 1) : Solid (blade u γ e d) ∧ 0 ∈ blade u γ e d := by
  have hm := (LB.compact u (γ*d) 1).inter_right
    (isClosed_le ((continuous_const (y:=γ*e)).mul (LB.proj 1)) (LB.proj 0))
  refine ⟨⟨hm,?_,?_⟩,LB.zero_mem u (mul_nonneg hg hd) zero_le_one,by simp⟩
  · intro x hx y hy α β ha hb he'
    have hxy := LB.mix ha hb he' hx.1 hy.1
    rw [← add_mul,he',one_mul] at hxy
    refine ⟨hxy,?_⟩
    simp only [mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (show γ*e*x 1≤x 0 from hx.2) ha,
      mul_le_mul_of_nonneg_left (show γ*e*y 1≤y 0 from hy.2) hb]
  have hsub : NK.box u 0 (1/4) (-1/2) ⊆ blade u γ e d := by
    intro x hx
    rw [NK.mem_box] at hx
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
    have hp : x 1 ≤ (1+u)/4 := by
      linarith only [h₁,h₄,mul_le_mul_of_nonneg_left h₂ hu.le]
    exact ⟨⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,h₃,by
      linarith only [h₄,hu,mul_nonneg hg hd]⟩,by
      change γ*e*x 1≤x 0
      linarith only [h₁,h,mul_le_mul_of_nonneg_left hp (mul_nonneg hg he)]⟩
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub hm.measure_lt_top.ne)
  rw [NK.areaBox hu le_rfl (by norm_num)]
  have := vol_pos hu
  positivity

def side (u γ b d t : ℝ) := u*b+d*(t+γ*b)

def tilted (u γ b e d t : ℝ) := shell (blade u γ e d) (-NK.vec (γ*b)) (t+γ*b)

theorem mem_tilt (hg : 0≤γ) (he : 0≤e) (ht : 0<t+γ*b) :
    x∈tilted u γ b e d t ↔ x 0 ∈ Icc (γ*(e*x 1-b)) t ∧
      x 1 ∈ Icc 0 (t+γ*side u γ b d t+(u-1)*x 0) := by
  constructor
  · rintro ⟨x,⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅⟩,rfl⟩
    change γ*e*x 1≤x 0 at h₅
    simp only [mem_Icc,PiLp.add_apply,PiLp.neg_apply,NK.vec0,NK.vec1,PiLp.smul_apply,
      smul_eq_mul,neg_zero,zero_add,side]
    exact ⟨⟨by linarith only [mul_le_mul_of_nonneg_left h₅ ht.le],
      by linarith only [mul_le_mul_of_nonneg_left h₂ ht.le]⟩,mul_nonneg ht.le h₃,
      by linarith only [mul_le_mul_of_nonneg_left h₄ ht.le]⟩
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  refine ⟨(t+γ*b)⁻¹ • (NK.vec (γ*b)+x),?_,by
    dsimp only;rw [smul_inv_smul₀ ht.ne',neg_add_cancel_left]⟩
  simp only [blade,LB.slice,mem_inter_iff,mem_setOf_eq,mem_Icc,PiLp.add_apply,NK.vec0,
    NK.vec1,PiLp.smul_apply,smul_eq_mul,zero_add]
  have hx : 0≤γ*b+x 0 := by linarith only [h₁,mul_nonneg (mul_nonneg hg he) h₃]
  refine ⟨⟨⟨mul_nonneg (inv_pos.mpr ht).le hx,?_⟩,mul_nonneg (inv_pos.mpr ht).le h₃,?_⟩,?_⟩
  · rw [inv_mul_le_iff₀ ht]; linarith only [h₂]
  · unfold side at h₄
    rw [mul_left_comm (u-1),← sub_le_iff_le_add,← mul_sub,inv_mul_le_iff₀ ht]
    linarith only [h₄]
  rw [mul_left_comm (γ*e)]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁]) (inv_pos.mpr ht).le

end Planar.OK
