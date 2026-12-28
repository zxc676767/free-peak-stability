import LUResult
import LWClassify
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open LW JS

/-- Free translation, the prescribed homothety factor, and a
single constant simultaneously for both deficits and every weight. -/
theorem scaled (hn : 0<n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      ∃ w, ∀ t∈Icc (0:ℝ) 1,
        min (t*rad A) ((1-t)*rad B)*(err A B w)^2 ≤
          K*(rad (JS.mix A B t)-scale A B t) ∧
        (n:ℝ)*(scale A B t)^(n-1)*min (t*rad A) ((1-t)*rad B)*(err A B w)^2 ≤
          K*(volume.real (JS.mix A B t)-(scale A B t)^n) := LW.scaled hn (quantitative hn)

theorem nonflat (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {A : ℝ} (ha : 0<A) :
    ∃ b ∈ Ioo (0:ℝ) 1, ∀ᶠ f in near n s,
      A*Real.sqrt (V.errorV s f) ≤ FP.dist s f →
      b*V.errorV s f ≤ mismatch s u v f ∧
      V.coeff n s*offsetF s u v f^(n+1) ≤ (1-b)*V.errorV s f := JS.nonflat hn hs h (quantitative hn) ha

end Planar.LU
