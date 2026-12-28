import NKBase
import JGTVOffset

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def trial (u a : ℝ) := LB.slice u ((1+u)*a) (1-a)

theorem trial_solid (ang : Angle u a) : Solid (trial u a) := by
  have hu := ang.hu
  have ha := ang.ha
  refine ⟨LB.compact ..,?_,?_⟩
  · intro x hx y hy α β ha hb he
    have h := LB.mix ha hb he hx hy
    rwa [← add_mul,he,one_mul] at h
  unfold trial
  rw [slice_volume hu (by positivity) ang.hb.le]
  exact add_pos_of_pos_of_nonneg (mul_pos (vol_pos hu) (pow_pos ang.hb _))
    (mul_nonneg (by positivity) ang.hb.le)

theorem trial_mem (ang : Angle u a) : 0∈trial u a := by
  have hu := ang.hu
  have ha := ang.ha
  exact LB.zero_mem u (by positivity) ang.hb.le

theorem trial_vol (ang : Angle u a) : volume.real (trial u a) = V₀ u*(1-a^2) := by
  have hu := ang.hu
  have ha := ang.ha
  rw [trial,slice_volume hu (by positivity) ang.hb.le,V₀]
  ring

theorem trial_shell (u a d : ℝ) (ht : 0<t) :
    shell (trial u a) (-vec d) t = box u ((1+u)*a*t) ((1-a)*t) d := by
  ext x
  rw [mem_box]
  constructor
  · rintro ⟨x,⟨⟨h0,h1⟩,h2,h3⟩,rfl⟩
    simp only [PiLp.add_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,vec0,vec1,neg_zero,
      zero_add,neg_add_cancel_comm,mem_Icc]
    exact ⟨⟨by linarith only [mul_nonneg ht.le h0],by linarith only [mul_le_mul_of_nonneg_left h1 ht.le]⟩,
      mul_nonneg ht.le h2,by linarith only [mul_le_mul_of_nonneg_left h3 ht.le]⟩
  rintro ⟨⟨h0,h1⟩,h2,h3⟩
  refine ⟨t⁻¹ • (vec d+x),?_,by dsimp only;rw [smul_inv_smul₀ ht.ne',neg_add_cancel_left]⟩
  simp only [trial,LB.slice,mem_setOf_eq,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,vec0,
    vec1,zero_add,mem_Icc]
  refine ⟨⟨mul_nonneg (inv_pos.mpr ht).le (by linarith),?_⟩,
    mul_nonneg (inv_pos.mpr ht).le h2,?_⟩
  · field_simp
    rw [div_le_iff₀ ht]
    linarith
  field_simp
  rw [div_le_div_iff_of_pos_right ht]
  linarith

end Planar.NK
