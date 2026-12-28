import NQResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}
variable {F G : ℝ → ℝ} {l d k : ℝ}

theorem T_bound (s : ℝ) (ha : 0<a) (hx : x∈Icc a b) (hy : y∈Icc a b) :
    |T s y-T s x| ≤ Real.exp (|s| *b) * |y-x| := by
  have hder (z : ℝ) (hz : z∈Icc a b) :
      ‖deriv (T s) z‖ ≤ Real.exp (|s| *b) := by
    rw [(T_deriv s z).deriv,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact mul_le_mul (neg_le_abs s) hz.2 (ha.le.trans hz.1) (abs_nonneg _)
  exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (T_deriv s z).differentiableAt) hder hx hy

theorem low_edge (h : Cross s u v F G) (ha : 0<a) (hau : a<u) (hax : a<x) (hx : x≤v) :
    (T s u - T s a) * |F x-G x| ≤ |T s x-T s u| * |F a-G a| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (h.below ha hau))]
  rcases lt_or_ge x u with ht|ht
  · have hh := h.bends a x u ha hax ht
    rw [abs_of_nonpos (sub_nonpos.mpr (h.below (ha.trans hax) ht)),
      abs_of_nonpos (sub_nonpos.mpr (T_strict s ht).le)]
    dsimp only at hh
    rw [h.lo] at hh
    linarith only [hh]
  rcases ht.eq_or_lt with h'|h'
  · rw [←h',h.lo]
    simp
  have hh := h.bends a u x ha hau h'
  rw [abs_of_nonneg (sub_nonneg.mpr (h.middle ht hx)),
    abs_of_nonneg (sub_nonneg.mpr (T_strict s h').le)]
  dsimp only at hh
  rw [h.lo] at hh
  linarith only [hh]

theorem high_edge (h : Cross s u v F G) (hvb : v<b) (hxb : x<b) (hx : u≤x) :
    (T s b - T s v) * |F x-G x| ≤ |T s x-T s v| * |F b-G b| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (h.above hvb))]
  rcases lt_or_ge v x with ht|ht
  · have hh := h.bends v x b (h.left.trans h.right) ht hxb
    rw [abs_of_nonpos (sub_nonpos.mpr (h.above ht)),
      abs_of_nonneg (sub_nonneg.mpr (T_strict s ht).le)]
    dsimp only at hh
    rw [h.hi] at hh
    linarith only [hh]
  rcases ht.eq_or_lt with h'|h'
  · rw [h',h.hi]
    simp
  have hh := h.bends x v b (h.left.trans_le hx) h' hvb
  rw [abs_of_nonneg (sub_nonneg.mpr (h.middle hx ht)),
    abs_of_nonpos (sub_nonpos.mpr (T_strict s h').le)]
  dsimp only at hh
  rw [h.hi] at hh
  linarith only [hh]

end Planar.NQ
