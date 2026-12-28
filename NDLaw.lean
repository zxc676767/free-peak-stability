import RefBase
import CenterDensity

/-! The density class in Section 3, using the standard definitions
for positive, zero and negative s. Transforming negative log heights
by T gives a convex cost in all three cases. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension Ref
variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

structure Law {n : ℕ} (s : ℝ) (f : Space n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : (∫ x, f x) = 1
  usc : UpperSemicontinuous f
  shape : (0 < s → ConcaveOn ℝ (positive f) (fun x => (f x)^s)) ∧
    (s = 0 → ConcaveOn ℝ (positive f) (fun x => Real.log (f x))) ∧
    (s < 0 → ConvexOn ℝ (positive f) (fun x => (f x)^s))

theorem of_density (hs : 0 < s) (h : Dimension.Density s f) : Law s f :=
  ⟨h.nonneg,h.integrable,h.mass,h.usc,fun _ => h.concave,
    fun he => (hs.ne' he).elim,fun hl => (not_lt.mpr hs.le hl).elim⟩

def level (f : Space n → ℝ) (y : ℝ) := {x | M f * Real.exp (-y) ≤ f x}
def rad (f : Space n → ℝ) (y : ℝ) := (volume.real (level f y))^(1/(n:ℝ))

theorem Law.sampling_prob (h : Law s f) : IsProbabilityMeasure (sampling f) := by
  constructor
  rw [sampling,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (Eventually.of_forall h.nonneg),
    h.mass,ENNReal.ofReal_one]

theorem Law.support_convex (h : Law s f) : Convex ℝ (positive f) := by
  rcases lt_trichotomy s 0 with hs|hs|hs
  · exact (h.shape.2.2 hs).1
  · exact (h.shape.2.1 hs).1
  · exact (h.shape.1 hs).1

theorem transform_pow {u : ℝ} (hs : s ≠ 0) (hu : 0 < u) :
    T s (-Real.log u) = (1 - u^s)/s := by
  rw [T,if_neg hs,Real.rpow_def_of_pos hu]
  rw [neg_mul_neg,mul_comm s]

theorem Law.cost (h : Law s f) :
    ConvexOn ℝ (positive f) (fun x => T s (-Real.log (f x))) := by
  refine ⟨h.support_convex,?_⟩
  intro x hx y hy a b ha hb he
  have hp := h.support_convex hx hy ha hb he
  simp only [smul_eq_mul]
  rcases lt_trichotomy s 0 with hs|hs|hs
  · rw [transform_pow hs.ne hp,transform_pow hs.ne hx,transform_pow hs.ne hy,
      ← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff_of_neg hs,div_mul_cancel₀ _ hs.ne]
    have h₁ := (h.shape.2.2 hs).2 hx hy ha hb he
    simp only [smul_eq_mul] at h₁
    linarith only [h₁,he]
  · simp only [T,if_pos hs]
    have h₁ := (h.shape.2.1 hs).2 hx hy ha hb he
    simp only [smul_eq_mul] at h₁
    linarith only [h₁]
  · rw [transform_pow hs.ne' hp,transform_pow hs.ne' hx,transform_pow hs.ne' hy,
      ← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hs]
    have h₁ := (h.shape.1 hs).2 hx hy ha hb he
    simp only [smul_eq_mul] at h₁
    linarith only [h₁,he]

theorem Law.convex_ge (h : Law s f) {c : ℝ} (hc : 0 < c) :
    Convex ℝ {x | c ≤ f x} := by
  intro x hx y hy a b ha hb he
  have hp : 0 < f x := hc.trans_le hx
  have hq : 0 < f y := hc.trans_le hy
  have hr : 0 < f (a • x + b • y) := h.support_convex hp hq ha hb he
  have hl := h.cost.2 hp hq ha hb he
  have hl₁ := (T_strict s).monotone (neg_le_neg (Real.log_le_log hc hx))
  have hl₂ := (T_strict s).monotone (neg_le_neg (Real.log_le_log hc hy))
  simp only [smul_eq_mul] at hl
  have hd := hl.trans (add_le_add (mul_le_mul_of_nonneg_left hl₁ ha)
    (mul_le_mul_of_nonneg_left hl₂ hb))
  rw [← add_mul,he,one_mul] at hd
  exact (Real.log_le_log_iff hc hr).mp (neg_le_neg_iff.mp ((T_strict s).le_iff_le.mp hd))

end Planar.ND