import LPMixed

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

/-- Bounded, nonnegative multiplier of the surface measure. -/
structure Weight (μ : Measure Ω) (w : Ω → ℝ) (R : ℝ) : Prop where
  meas : AEStronglyMeasurable w μ
  bounds : ∀ᵐ ω ∂μ, w ω ∈ Icc (0:ℝ) R

variable {w f : Ω → ℝ} {R : ℝ}

theorem Weight.int (h : Weight μ w R) (hf : Integrable f μ) :
    Integrable (fun ω => w ω * f ω) μ := by
  apply hf.bdd_mul' h.meas (c:=R)
  filter_upwards [h.bounds] with ω hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem Weight.rest (h : Weight μ w R) : Weight μ (fun ω => R-w ω) R := by
  refine ⟨aestronglyMeasurable_const.sub h.meas,?_⟩
  filter_upwards [h.bounds] with ω hx
  exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem Weight.split (h : Weight μ w R) (hf : Integrable f μ) :
    (∫ ω, (R-w ω)*f ω ∂μ) = R*(∫ ω, f ω ∂μ) - ∫ ω, w ω*f ω ∂μ := by
  simp only [sub_mul,integral_sub (hf.const_mul R) (h.int hf),integral_const_mul]

def Chain.change (D : Chain μ) (h : Weight μ w R) (c : ℝ) : Chain μ where
  τ := D.τ
  m := fun ω => w ω * D.m ω
  c := c
  meas := D.meas
  nn := by
    filter_upwards [h.bounds,D.nn] with ω hw hd
    exact mul_nonneg hw.1 hd
  mass := h.int D.mass
  moment := by
    simpa only [mul_left_comm _ (w _) _] using h.int D.moment

theorem Chain.tip_change (D : Chain μ) (h : Weight μ w R) (c : ℝ) :
    (D.change h c).tip = c + ∫ ω, w ω * (D.τ ω*D.m ω) ∂μ := by
  simp only [tip,change,mul_left_comm _ (w _) _]

/-- Four charts of a planar surface measure. For each observation ω one may assign
any nonnegative masses to the four charts. The usual application has one normal
per observation. -/
structure Data (μ : Measure Ω) where
  U : Chain μ
  D : Chain μ
  l : Ω → ℝ
  r : Ω → ℝ
  il : Integrable l μ
  ir : Integrable r μ
  nl : ∀ᵐ ω ∂μ, 0 ≤ l ω
  nr : ∀ᵐ ω ∂μ, 0 ≤ r ω

end Planar.LP
