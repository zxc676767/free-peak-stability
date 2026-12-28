import HPPlaneForm

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Form V} {H : V → Ω → ℝ} {α : Ω → ℝ}

/-- Input from the surface-measure construction in FreeGeometry, Section 7.
The body P here is rescaled by d=B-A. Its surface density is f+c-α.
The form and support functions are abstract; this packages the geometric
hypotheses rather than a proof of the Minkowski existence theorem. -/
structure Surface (A : Form V) (K P : V) (H : V → Ω → ℝ)
    (μ : Measure Ω) (α : Ω → ℝ) (c f g h : ℝ) : Prop where
  unit : A.B K K = 1
  base : ∀ Z, Integrable (H Z) μ ∧ (∫ ω, H Z ω ∂μ) = 2*A.B Z K
  scaled : ∀ Z, Integrable (fun ω => H Z ω*(f+c-α ω)) μ ∧
    (∫ ω, H Z ω*(f+c-α ω) ∂μ) = 2*A.B Z P
  balance : (∫ ω, H K ω * α ω ∂μ) = 2*c
  supports : ∀ᵐ ω ∂μ, 0 ≤ H K ω ∧ 0 ≤ H P ω ∧ H P ω ≤ (f+g)*H K ω
  bounds : ∀ᵐ ω ∂μ, α ω ≤ f+c ∧ (0 < H K ω → c-h ≤ α ω)

namespace Surface
variable (S : Surface A K P H μ α c f g h)
include S

theorem dual (Z : V) :
    (∫ ω, H Z ω * α ω ∂μ) = (f+c)*(2*A.B Z K)-2*A.B Z P := by
  have eq (ω : Ω) : H Z ω * α ω = (f+c)*H Z ω - H Z ω*(f+c-α ω) := by ring
  simp_rw [eq]
  rw [integral_sub ((S.base Z).1.const_mul _) (S.scaled Z).1,
    integral_const_mul,(S.base Z).2,(S.scaled Z).2]

theorem mixed : A.B P K = f := by
  have hx := S.dual K
  rw [S.balance,S.unit,A.symm K P] at hx
  linarith only [hx]

theorem area_nn : 0 ≤ A.B P P := by
  have he : 0 ≤ ∫ ω, H P ω*(f+c-α ω) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [S.supports,S.bounds] with ω hs hb
    exact mul_nonneg hs.2.1 (sub_nonneg.mpr hb.1)
  rw [(S.scaled P).2] at he
  linarith only [he]

def residual (H : V → Ω → ℝ) (K P : V) (α : Ω → ℝ) (c f g h : ℝ) (ω : Ω) :=
  ((f+g)*H K ω-H P ω)*(α ω-(c-h))

theorem residual_nn : 0 ≤ᵐ[μ] residual H K P α c f g h := by
  filter_upwards [S.supports,S.bounds] with ω hs hb
  change 0 ≤ ((f+g)*H K ω-H P ω)*(α ω-(c-h))
  rcases hs.1.eq_or_lt with hz|hz
  · have hp : H P ω = 0 := le_antisymm (by simpa [← hz] using hs.2.2) hs.2.1
    simp [← hz,hp]
  exact mul_nonneg (sub_nonneg.mpr hs.2.2) (sub_nonneg.mpr (hb.2 hz))

theorem residual_eq :
    Integrable (residual H K P α c f g h) μ ∧
    (∫ ω, residual H K P α c f g h ω ∂μ) = 2*(A.B P P-f^2+g*h) := by
  have he : residual H K P α c f g h = (fun ω => (f+h)*((f+g)*H K ω-H P ω) -
      ((f+g)*(H K ω*(f+c-α ω))-H P ω*(f+c-α ω))) := by
    ext ω
    unfold residual
    ring
  rw [he]
  have hi : Integrable (fun ω => (f+g)*H K ω-H P ω) μ :=
    ((S.base K).1.const_mul _).sub (S.base P).1
  have hj : Integrable (fun ω => (f+g)*(H K ω*(f+c-α ω))-H P ω*(f+c-α ω)) μ :=
    ((S.scaled K).1.const_mul _).sub (S.scaled P).1
  refine ⟨(hi.const_mul _).sub hj,?_⟩
  rw [integral_sub (hi.const_mul _) hj,integral_const_mul,
    integral_sub ((S.base K).1.const_mul _) (S.base P).1,
    integral_sub ((S.scaled K).1.const_mul _) (S.scaled P).1,
    integral_const_mul,integral_const_mul,(S.scaled K).2,(S.scaled P).2,
    (S.base K).2,(S.base P).2,S.unit,A.symm K P,S.mixed]
  ring

theorem area_bound : f^2-g*h ≤ A.B P P := by
  have hu := integral_nonneg_of_ae S.residual_nn
  rw [S.residual_eq.2] at hu
  linarith only [hu]

theorem area_eq :
    A.B P P = f^2-g*h ↔ residual H K P α c f g h =ᵐ[μ] 0 := by
  rw [← integral_eq_zero_iff_of_nonneg_ae S.residual_nn S.residual_eq.1,S.residual_eq.2]
  constructor <;> intro he <;> linarith only [he]

end Surface

end Planar.HP
