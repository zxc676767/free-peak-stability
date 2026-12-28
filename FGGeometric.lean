import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

def objective (F L : ℝ → ℝ) (c : ℝ) :=
  min (F c) (Real.sqrt (F (-c) * L (-c)))

private theorem geom_cross (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * Real.sqrt (x*u) * Real.sqrt (y*v) ≤ x*v + y*u := by
  have ht := sq_nonneg (Real.sqrt (x*v)-Real.sqrt (y*u))
  rw [sub_sq,Real.sq_sqrt (mul_nonneg hx hv),Real.sq_sqrt (mul_nonneg hy hu),
    mul_assoc,← Real.sqrt_mul (mul_nonneg hx hv)] at ht
  rw [mul_assoc,← Real.sqrt_mul (mul_nonneg hx hu),show x*u*(y*v)=x*v*(y*u) by ring]
  linarith only [ht]

theorem geom_lt (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 < a) (hb : 0 < b) (hX : a*x+b*y < X) (hU : a*u+b*v < U) :
    a*Real.sqrt (x*u)+b*Real.sqrt (y*v) < Real.sqrt (X*U) := by
  have h₁ : 0 ≤ a*x+b*y := by positivity
  have h₂ : 0 ≤ a*u+b*v := by positivity
  have h₃ := h₁.trans_lt hX
  have h₄ := h₂.trans_lt hU
  by_contra! h
  have hw := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (mul_pos h₃ h₄).le,add_sq,mul_pow,mul_pow,
    Real.sq_sqrt (mul_nonneg hx hu),Real.sq_sqrt (mul_nonneg hy hv)] at hw
  refine (not_lt.mpr hw) (lt_of_le_of_lt ?_ ((mul_le_mul_of_nonneg_right hX.le h₂).trans_lt
    (mul_lt_mul_of_pos_left hU h₃)))
  linarith only [mul_le_mul_of_nonneg_left (geom_cross hx hy hu hv) (mul_pos ha hb).le]

theorem neg_mem (hx : x ∈ Icc (-1:ℝ) 1) : -x ∈ Icc (-1:ℝ) 1 :=
  ⟨neg_le_neg hx.2,neg_le.mp (by simpa using hx.1)⟩

theorem objective_strict (hF : StrictConcaveOn ℝ (Icc (-1:ℝ) 1) F)
    (hL : StrictConcaveOn ℝ (Icc (-1:ℝ) 1) L)
    (f₀ : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ F c) (l₀ : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ L c) :
    StrictConcaveOn ℝ (Icc (-1:ℝ) 1) (objective F L) := by
  refine ⟨hF.1,?_⟩
  intro x hx y hy hxy a b ha hb he
  have h₁ := hF.2 hx hy hxy ha hb he
  have h₂ := hF.2 (neg_mem hx) (neg_mem hy) (neg_injective.ne hxy) ha hb he
  have h₃ := hL.2 (neg_mem hx) (neg_mem hy) (neg_injective.ne hxy) ha hb he
  simp only [smul_eq_mul,objective] at h₁ h₂ h₃ ⊢
  rw [show -(a*x+b*y)=a*(-x)+b*(-y) by ring]
  refine lt_min ((add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le)).trans_lt h₁) ?_
  have h₄ := geom_lt (f₀ _ (neg_mem hx)) (f₀ _ (neg_mem hy)) (l₀ _ (neg_mem hx))
    (l₀ _ (neg_mem hy)) ha hb h₂ h₃
  exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)).trans_lt h₄

end Planar.FG

