import OKMaximum

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {w : ℝ}
def edge (u : ℝ) := min u u⁻¹
theorem edge_pos (hu : 0<u) : 0<edge u := lt_min hu (inv_pos.mpr hu)
theorem edge_le (hu : 0<u) : edge u ≤ 1 := by
  rcases le_total u 1 with h|h
  · exact (min_le_left u _).trans h
  exact (min_le_right _ u⁻¹).trans ((inv_le_one₀ hu).mpr h)

theorem enclose (hu : 0<u) (hb : 0<b) :
    let γ := (1+u)*b
    let C := (1+edge u)*b
    ∃ z : E, ∀ t>0, LB.slice u γ t ⊆ shell (LB.slice u 0 1) z (t+C) := by
  intro γ C
  have hp : 0<C := by have := edge_pos hu;unfold C;positivity
  have he : C=γ ∨ u*C=γ := by
    rcases min_choice u u⁻¹ with h|h
    · left;unfold C edge;rw [h]
    right;unfold C edge γ;rw [h,← mul_assoc u, mul_add,mul_inv_cancel₀ hu.ne'];ring
  obtain ⟨d,hd,hC,hγ⟩ : ∃ d : ℝ, 0≤d ∧ d≤C ∧ γ=C+(u-1)*d := by
    rcases he with h|h
    · exact ⟨0,le_rfl,hp.le,by rw [h];ring⟩
    exact ⟨C,hp.le,le_rfl,by linarith only [h]⟩
  refine ⟨-NK.vec d,?_⟩
  intro t ht x hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
  have hr := add_pos ht hp
  refine ⟨(t+C)⁻¹ • (NK.vec d + x),?_,by
    dsimp only;rw [smul_inv_smul₀ hr.ne',neg_add_cancel_left]⟩
  simp only [LB.slice,mem_setOf_eq,mem_Icc,PiLp.add_apply,NK.vec0,NK.vec1,
    PiLp.smul_apply,smul_eq_mul,zero_add,add_zero]
  refine ⟨⟨mul_nonneg (inv_pos.mpr hr).le (add_nonneg hd h₁),?_⟩,
    mul_nonneg (inv_pos.mpr hr).le h₃,?_⟩
  · rw [inv_mul_le_iff₀ hr];linarith only [hC,h₂]
  rw [mul_left_comm (u-1),← sub_le_iff_le_add,← mul_sub,inv_mul_le_iff₀ hr]
  linarith only [h₄,hγ]

theorem box_delta (hu : 0<u) (hb : 0<b) (ht : 0<t) {z : E}
    (h : LB.slice u ((1+u)*b) t ⊆ shell (LB.slice u 0 1) z (t+(1+edge u)*b)) :
    HG.delta (LB.slice u ((1+u)*b) t) (shell (LB.slice u 0 1) z (t+(1+edge u)*b))
      ≤ V₀ u * b * (2*edge u + 4*b)*(t+1)^2 := by
  have he := edge_pos hu
  have hv := vol_pos hu
  have hW := body_solid hu one_pos
  rw [HG.delta,diff_eq_empty.mpr h,measureReal_empty,zero_add,
    measureReal_diff h (LB.compact ..).measurableSet
      (shell_compact hW _ _).measure_lt_top.ne,shell_vol _ _ (by positivity),
    slice_volume hu (by positivity) ht.le,body_vol hu one_pos]
  have h₁ := mul_le_mul_of_nonneg_left (show t≤(t+1)^2 by nlinarith only [ht,sq_nonneg t])
    (show 0≤2*V₀ u*b*edge u by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤1+edge u by positivity)
    (show 1+edge u ≤ 2*(t+1) by linarith only [edge_le hu,ht]) 2)
    (show 0≤V₀ u*b^2 by positivity)
  unfold V₀ at *
  linarith only [h₁,h₂]

end Planar.OK
