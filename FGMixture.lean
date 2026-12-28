import FGLimit
import FGPolynomial

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

/-- The analytic variance expansion for a polynomial of level volumes.
In dimension m+2 the coefficients of degrees zero, one, two are
1, (m+2)x and (m+2)(m+1)z/2, respectively. All remaining coefficients
are arbitrary and the normalization uses the exact mass. -/
theorem mixture_limit (hs : 0 < 1+((m+2:ℕ):ℝ)*s) (x z : ℝ) (a : ℕ → ℝ) :
    Tendsto (fun t => vgap (m+2) s (BP.moment 1 (poly m x z a t ∘ T s))/t^2)
      (𝓝[>] 0) (𝓝 (x^2-z)) := by
  refine (series_limit hs x z (rest_cont m s a)).congr ?_
  intro t
  rw [vgap,vgap,poly_moment hs x z a t (by decide : 0 ≤ 2),
    poly_moment hs x z a t (by decide : 1 ≤ 2),poly_moment hs x z a t (by decide : 2 ≤ 2)]

end Planar.FG
