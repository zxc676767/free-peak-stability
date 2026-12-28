import LPInt

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

theorem transport (P : KL.Face A Y) (h : Exposed A Y X)
    (hp : q<p) (ht : t∈Ioc q p) :
    roof A Y p + (p-t)*(X q).1 - roof A Y t ∈
      Icc (0:ℝ) ((p-q)*(P.r-P.l)) := by
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (ordered h ht.1) (sub_nonneg.mpr ht.2)
    linarith only [h₁,roof_ge h t p]
  have hu : (X q).1 - (X p).1 ≤ P.r-P.l :=
    sub_le_sub (P.support _ (h _).1).2 (P.support _ (h _).1).1
  have hh := mul_le_mul (sub_le_sub_left ht.1.le p) hu
    (sub_nonneg.mpr (ordered h hp)) (sub_nonneg.mpr hp.le)
  linarith only [hh,roof_ge h p t]

theorem cost (P : KL.Face A Y) (h : Exposed A Y X) (D : Chain μ)
    (hp : q<p) :
    let a := roof A Y p + p*(X q).1
    let b := (X q).1
    ∀ᵐ ω ∂μ, D.τ ω ∈ Ioc q p →
      (a*D.m ω-b*(D.τ ω*D.m ω)-D.density A Y ω) ∈
        Icc (0:ℝ) ((p-q)*(P.r-P.l)*D.m ω) := by
  intro a b
  filter_upwards [D.nn] with ω hm
  intro ht
  obtain ⟨h₁,h₂⟩ := transport P h hp ht
  unfold a b Chain.density
  constructor
  · linarith only [mul_nonneg h₁ hm]
  linarith only [mul_le_mul_of_nonneg_right h₂ hm]

theorem cross_quad (a b x y r t p z u v w : ℝ) :
    quad (a+x) (r+t) p (b+y) - quad a r p b - quad x t p y -
      ((z*b+v)-(t*a+u)) =
    ((r-p*a+p*b)*y-b*(z-w)-v) - ((r-p*a+p*b)*x-b*(t-w)-u) := by
  unfold quad
  ring

end Planar.LP
