import IACHull
import QANear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

/-- Violation of the displaced supporting plane by a marked point, measured
at the old radial normal and divided by the perturbation scale. -/
def violation (C : Set (Space n)) (x : Space n) (δ : ℝ) (F : Dir n → ℝ) (ω : Dir n) :=
  max ((nu C 0 ω x - 1)/δ - F ω) 0

theorem comparison {c c₀ a b f : ℝ} (hd : 0<δ) (hc : 0≤c) (hM : |c|≤M)
    (hε : |c-c₀|≤ε) (ha : a≤1+δ*f) :
    -(c*((1-max a b)/δ)) ≤ c₀*f+ε*|f|+M*max ((b-1)/δ-f) 0 := by
  let t := max ((b-1)/δ-f) 0
  have ht : 0≤t := le_max_right _ _
  have h₁ : (max a b-1)/δ ≤ f+t := by
    rcases max_choice a b with he|he
    · rw [he]
      exact le_trans ((div_le_iff₀ hd).mpr (by linarith only [ha] : a-1 ≤ f*δ))
        (le_add_of_nonneg_right ht)
    rw [he]
    linarith only [show (b-1)/δ-f ≤ t from le_max_left _ _]
  have h₂ : (c-c₀)*f ≤ ε*|f| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)
  rw [←mul_neg,←neg_div,neg_sub]
  change _ ≤ c₀*f+ε*|f|+M*t
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,h₂,
    mul_le_mul_of_nonneg_right ((le_abs_self c).trans hM) ht]

theorem coef_nonneg {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (n : ℕ) : 0≤coef n x y :=
  mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hx i) (pow_nonneg hy _)) hx

theorem point_bound (hs : PR.Solid C) (hz : 0∈interior C)
    (ht : PR.Solid T) (hw : 0∈interior T) (hd : 0<δ)
    (hc : Controlled C (adjoin T x) K M ε) (hω : Touch C ω.1 (nu C 0 ω))
    (hb : supVal T (nu C 0 ω) ≤ 1+δ*F ω) :
    (power (adjoin T x) ω-power C ω)/δ ≤
    (n:ℝ)*power K ω*F ω+ε*|F ω|+M*violation C x δ F ω := by
  have hp := solid ht x
  have hi := interior_mono (left T x) hw
  have h := support_lower hs hz hp hi hω hd
  rw [sup_upper ht x,hω.support] at h
  rw [←neg_sub (power C ω),neg_div]
  refine (neg_le_neg h).trans ?_
  exact comparison hd (coef_nonneg (ray hs hz hω.nz).1.le (ray hp hi hω.nz).1.le n)
    (hc ω).1 (hc ω).2 hb

end Planar.IAC
