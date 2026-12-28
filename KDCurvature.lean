import HGBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
abbrev I := Icc (0:ℝ) 1

theorem mix_mem (ht : t ∈ I) (hx : x ∈ I) (hy : y ∈ I) :
    (1-t)*x+t*y ∈ I :=
  (convex_Icc (0:ℝ) 1) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

def gap (W : ℝ → ℝ) (t x y : ℝ) :=
  W ((1-t)*x+t*y) - ((1-t)*W x+t*W y)

theorem gap_rev (W : ℝ → ℝ) (t x y : ℝ) :
    gap W t y x = gap W (1-t) x y := by
  unfold gap
  rw [sub_sub_cancel,add_comm (t*x),add_comm (t*W x)]

theorem curvature (h : ConcaveOn ℝ I W) (ht : t ∈ I)
    (hr : r ∈ I) (hp : p ∈ I) (hq : q ∈ I) (he : r+q=2*p) :
    gap W t p q ≤ (W p-W r)-(W q-W p) := by
  have hd : 0 < 1+t := add_pos_of_pos_of_nonneg zero_lt_one ht.1
  have heq : (t/(1+t)) • r + (1/(1+t)) • ((1-t)*p+t*q) = p := by
    simp only [smul_eq_mul]
    field_simp
    linear_combination t * he
  have hs := h.2 hr (mix_mem ht hp hq) (div_nonneg ht.1 hd.le)
    (div_nonneg zero_le_one hd.le) (show t/(1+t)+1/(1+t)=1 by field_simp; ring)
  simp only [smul_eq_mul] at hs heq
  rw [heq,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hd] at hs
  have ht' : gap W t p q ≤ t*((W p-W r)-(W q-W p)) := by
    unfold gap
    linarith only [hs]
  have h0 : 0 ≤ (W p-W r)-(W q-W p) := by
    have h2 := h.2 hr hq (show 0 ≤ (1:ℝ)/2 by norm_num)
      (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h2
    rw [show 1/2*r+1/2*q=p by linarith only [he]] at h2
    linarith only [h2]
  exact ht'.trans (mul_le_of_le_one_left h0 ht.2)
end Planar.KD
