import PRInterpolate

/-! Convert the single transformed cost into the three density conventions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Ref CX
variable {s : ℝ} {F : ℝ → ℝ}
open Dimension
variable {n : ℕ} {m a b u v : ℝ} {x y : Space n}

theorem shape_of_cost {f : Space n → ℝ}
    (h : ConvexOn ℝ (positive f) (fun x => T s (-Real.log (f x)))) :
    (0 < s → ConcaveOn ℝ (positive f) (fun x => (f x)^s)) ∧
    (s = 0 → ConcaveOn ℝ (positive f) (fun x => Real.log (f x))) ∧
    (s < 0 → ConvexOn ℝ (positive f) (fun x => (f x)^s)) := by
  refine ⟨fun hs => ⟨h.1,?_⟩,fun hs => ⟨h.1,?_⟩,fun hs => ⟨h.1,?_⟩⟩
  · intro x hx y hy a b ha hb he
    have hh := h.2 hx hy ha hb he
    simp only [smul_eq_mul] at hh ⊢
    rw [ND.transform_pow hs.ne' (h.1 hx hy ha hb he),ND.transform_pow hs.ne' hx,
      ND.transform_pow hs.ne' hy,← mul_div_assoc,← mul_div_assoc,← add_div,
      div_le_div_iff_of_pos_right hs] at hh
    linarith only [hh,he]
  · intro x hx y hy a b ha hb he
    have hh := h.2 hx hy ha hb he
    simp only [smul_eq_mul,T,if_pos hs] at hh
    simp only [smul_eq_mul]
    linarith only [hh]
  · intro x hx y hy a b ha hb he
    have hh := h.2 hx hy ha hb he
    simp only [smul_eq_mul] at hh ⊢
    rw [ND.transform_pow hs.ne (h.1 hx hy ha hb he),ND.transform_pow hs.ne hx,
      ND.transform_pow hs.ne hy,← mul_div_assoc,← mul_div_assoc,← add_div,
      le_div_iff_of_neg hs,div_mul_cancel₀ _ hs.ne] at hh
    linarith only [hh,he]

end Planar.PR