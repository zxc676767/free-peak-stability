import FGSeries

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

/-- Dimensions are written n=m+2. With x=V(K[n−1],P)/|K| and
z=V(K[n−2],P,P)/|K|, the mixed-volume polynomial |uK+tP|/|K|
has this form. The coefficients of degrees 3 through n are arbitrary. -/
def poly (m : ℕ) (x z : ℝ) (a : ℕ → ℝ) (t u : ℝ) :=
  u^(m+2) + (↑(m+2:ℕ):ℝ)*x*t*u^(m+1) +
  (↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*t^2*u^m +
  t^3 * ∑ j ∈ Finset.range m, a j*t^j*u^(m-1-j)

def rest (m : ℕ) (s : ℝ) (a : ℕ → ℝ) (t : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range m, a j*t^j*J (m-1-j) s i

theorem rest_cont (m : ℕ) (s : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    ContinuousAt (fun t => rest m s a t i) 0 := by
  unfold rest
  fun_prop

theorem poly_moment (hs : 0 < 1+((m+2:ℕ):ℝ)*s) (x z : ℝ) (a : ℕ → ℝ)
    (t : ℝ) {i : ℕ} (hi : i ≤ 2) :
    BP.moment 1 (poly m x z a t ∘ T s) i = series m s x z (rest m s a) t i := by
  let f (k : ℕ) (y : ℝ) := Real.exp (-y) * (T s y)^k * y^i
  let b := (↑(m+2:ℕ):ℝ)*x*t
  let c := (↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*t^2
  let g (j : ℕ) (y : ℝ) := a j*t^j*f (m-1-j) y
  have hf (k : ℕ) (hk : k ≤ m+2) : IntegrableOn (f k) (Ioi 0) :=
    ref_int (smaller hs hk) hi
  have hg (j : ℕ) (_ : j ∈ Finset.range m) : IntegrableOn (g j) (Ioi 0) :=
    (hf _ (by omega : m-1-j ≤ m+2)).const_mul _
  have hg' : IntegrableOn (fun y => ∑ j ∈ Finset.range m, g j y) (Ioi 0) :=
    integrable_finset_sum _ hg
  have h₁ : IntegrableOn (fun y => f (m+2) y + b*f (m+1) y) (Ioi 0) := (hf (m+2) le_rfl).add ((hf (m+1) (by omega)).const_mul b)
  have h₂ : IntegrableOn (fun y => f (m+2) y + b*f (m+1) y + c*f m y) (Ioi 0) := h₁.add ((hf m (by omega)).const_mul c)
  have e : (fun y => Real.exp (-y)*((poly m x z a t ∘ T s) y)^1*y^i) =
      fun y => f (m+2) y + b*f (m+1) y + c*f m y + t^3*(∑ j ∈ Finset.range m, g j y) := by
    ext y
    have es : ∑ j ∈ Finset.range m, g j y =
        Real.exp (-y) * (∑ j ∈ Finset.range m, a j*t^j*(T s y)^(m-1-j))*y^i := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold g f
      ring
    rw [es]
    simp only [Function.comp_apply,pow_one,poly,b,c,f]
    ring
  rw [BP.moment,e,integral_add h₂ ((hg'.const_mul (t^3))),
    integral_add h₁ ((hf m (by omega)).const_mul c),
    integral_add (hf (m+2) le_rfl) ((hf (m+1) (by omega)).const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_finset_sum _ hg]
  simp only [g,integral_const_mul]
  rfl

end Planar.FG
