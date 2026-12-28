import JWPrice
import JWProb

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
/-- On a face meeting the origin the allowed perturbation can vary
along a ray, with slope from the origin nonincreasing. -/
def allowed (l : ℝ → ℝ) := AntitoneOn (fun r => l r / r) (Ioc 0 1)

def excess (c d l : ℝ) := fee d l - c*(d-3*l)

theorem plus_bound {d l : ℝ} (hx : 0 < x) (ht : tail3 x = 3*(1-c)) :
    mass3 x*d ≤ excess c d l := by
  obtain ⟨h1,h2⟩ := quantile3 hx ht
  have h := (le_abs_self _).trans (price x d l)
  rw [h1] at h
  unfold excess
  rw [← h2]
  linarith only [h]

theorem minus_bound {d l : ℝ} (hy : 0 < y) (ht : tail3 y = 3*(1-(-c))) :
    -mass3 y*d ≤ excess c d l := by
  obtain ⟨h1,h2⟩ := quantile3 hy ht
  have h := (neg_le_abs _).trans (price y d l)
  rw [h1] at h
  unfold excess
  rw [← h2]
  linarith only [h]

theorem ordinary {d l β : ℝ} (hx : 0 < x) (tx : tail3 x = 3*(1-c))
    (hy : 0 < y) (ty : tail3 y = 3*(1-(-c)))
    (hb : -mass3 y ≤ β) (hb' : β ≤ mass3 x) :
    β*d ≤ excess c d l := by
  rcases le_total 0 d with h|h
  · exact (mul_le_mul_of_nonneg_right hb' h).trans (plus_bound hx tx)
  exact (mul_le_mul_of_nonpos_right hb h).trans (minus_bound hy ty)

theorem pivot {l : ℝ → ℝ} (hl : allowed l) (hy : 0 < y) (hz : 0 < z)
    (ty : tail3 y = 3*(1-(-c))) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    (1-2*cdf 3 (z/r)-c) * l r ≤
      (1-2*cdf 3 (z/r)-c) * (r*(l (min 1 (z/y)) / min 1 (z/y))) := by
  let p := min 1 (z/y)
  have hp : p ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (div_pos hz hy),min_le_left _ _⟩
  have he := (quantile3 hy ty).1
  rcases le_total r (z/y) with h|h
  · have hu := (cdf_mono 3) (show y ≤ z/r by
      rw [le_div_iff₀ hr.1,mul_comm]
      exact (le_div_iff₀ hy).mp h)
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    rw [mul_comm r]
    exact (le_div_iff₀ hr.1).mp (hl hr hp (le_min hr.2 h))
  have hu := (cdf_mono 3) (show z/r ≤ y by
    rw [div_le_iff₀ hr.1,mul_comm]
    exact (div_le_iff₀ hy).mp h)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [mul_comm r]
  exact (div_le_iff₀ hr.1).mp (hl hp hr ((min_le_right _ _).trans h))
end Planar.JW
