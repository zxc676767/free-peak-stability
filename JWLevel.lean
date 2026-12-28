import JWBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
/-- Adding twice the homothety makes the three upper speeds positive. -/
def slice (c t : ℝ) := cut (t+(speed+2)*c) (t+c) (t+2*c)

def height (c : ℝ) (q : E) := max 0 (max (q 0-2*c)
  (max (q 1-b*q 0-c) (q 2-a*q 0-k*q 1-(speed+2)*c)))

theorem height_nn (c : ℝ) (q : E) : 0 ≤ height c q := le_max_left _ _

theorem height_iff {q : E} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ q i) ∧ height c q ≤ t ↔ q ∈ slice c t := by
  simp only [height,slice,cut,mem_setOf_eq,mem_Icc,max_le_iff,ht,true_and]
  constructor
  · rintro ⟨h,hz,hy,hx⟩
    exact ⟨⟨h _,by linarith⟩,⟨h _,by linarith⟩,h _,by linarith⟩
  rintro ⟨⟨h0,hz⟩,⟨h1,hy⟩,h2,hx⟩
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem zero_mem (hc : 0 ≤ c) (ht : 0 ≤ t) : (0 : E) ∈ slice c t := by
  simp [slice,cut,speed]
  all_goals repeat' apply And.intro
  all_goals positivity

theorem mix {α β : ℝ} {q r : E} (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β=1)
    (hq : q ∈ slice c u) (hr : r ∈ slice c v) :
    α • q + β • r ∈ slice c (α*u+β*v) := by
  rcases hq with ⟨⟨h0,hz⟩,⟨h1,hy⟩,h2,hx⟩
  rcases hr with ⟨⟨g0,gz⟩,⟨g1,gy⟩,g2,gx⟩
  change (α*q 0+β*r 0) ∈ Icc 0 (α*u+β*v+2*c) ∧
      (α*q 1+β*r 1) ∈ Icc 0 (α*u+β*v+c+b*(α*q 0+β*r 0)) ∧
      (α*q 2+β*r 2) ∈ Icc 0 (α*u+β*v+(speed+2)*c+a*(α*q 0+β*r 0)+k*(α*q 1+β*r 1))
  refine ⟨⟨add_nonneg (mul_nonneg ha h0) (mul_nonneg hb g0),?_⟩,
    ⟨add_nonneg (mul_nonneg ha h1) (mul_nonneg hb g1),?_⟩,
    add_nonneg (mul_nonneg ha h2) (mul_nonneg hb g2),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hz ha,mul_le_mul_of_nonneg_left gz hb,
      congrArg (fun x => x*c) he]
  · linarith only [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left gy hb,
      congrArg (fun x => x*c) he]
  · linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left gx hb,
      congrArg (fun x => x*((speed+2)*c)) he]
end Planar.JW
