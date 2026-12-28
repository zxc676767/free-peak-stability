import CenterOrder

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


/-- The positive-part quadratic cut off at height u². -/
def cap (u z : ℝ) : ℝ := min ((max z 0)^2) (u^2)

theorem cap_zero (u : ℝ) (hz : z ≤ 0) : cap u z = 0 := by
  rw [cap,max_eq_right hz,zero_pow (by decide : 2 ≠ 0),min_eq_left (sq_nonneg _)]

theorem cap_full (hu : 0 ≤ u) (hz : u ≤ z) : cap u z = u^2 := by
  rw [cap,max_eq_left (hu.trans hz),min_eq_right (pow_le_pow_left₀ hu hz _)]

theorem cap_bounds (u z : ℝ) : 0 ≤ cap u z ∧ cap u z ≤ u^2 :=
  ⟨le_min (sq_nonneg _) (sq_nonneg _),min_le_right _ _⟩

theorem support (u t x : ℝ) : ∃ a b : ℝ, x^2 - cap u (x-t) = a*x + b ∧
    ∀ y : ℝ, a*y + b ≤ y^2 - cap u (y-t) := by
  by_cases h : u^2 ≤ (max (x-t) 0)^2
  · refine ⟨2*x,-x^2-u^2,?_,fun y => ?_⟩
    · rw [cap,min_eq_right h]
      ring
    nlinarith only [(cap_bounds u (y-t)).2,sq_nonneg (x-y)]
  let z := min x t
  have hz : z ≤ t := min_le_right _ _
  refine ⟨2*z,-z^2,?_,fun y => ?_⟩
  · rw [cap,min_eq_left (not_le.mp h).le]
    rcases le_total x t with ht|ht
    · rw [max_eq_right (sub_nonpos.mpr ht)]
      simp only [z,min_eq_left ht]
      ring
    rw [max_eq_left (sub_nonneg.mpr ht)]
    simp only [z,min_eq_right ht]
    ring
  have hl : cap u (y-t) ≤ (y-z)^2 := by
    rcases le_total y t with hy|hy
    · rw [cap_zero u (sub_nonpos.mpr hy)]
      exact sq_nonneg _
    apply le_trans (min_le_left _ _)
    rw [max_eq_left (sub_nonneg.mpr hy)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left hz _) _
  linarith only [hl]

theorem test_convex (hp : p^2 = 1) (u t : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ => x^2 - cap u (p*(x-t))) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨c,d,he,hle⟩ := support u (p*t) (p*(a*x+b*y))
  have h₁ := hle (p*x)
  have h₂ := hle (p*y)
  simp only [mul_pow,hp,one_mul,← mul_sub] at he h₁ h₂
  rw [he]
  calc
    _ = a*(c*(p*x)+d)+b*(c*(p*y)+d) := by linear_combination -d*hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

end Planar.QS
