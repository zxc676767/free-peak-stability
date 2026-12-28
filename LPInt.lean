import LPHead

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

def Chain.density (D : Chain μ) (A : Set E) (Y : E →ₗ[ℝ] ℝ) :=
  fun ω => roof A Y (D.τ ω) * D.m ω

theorem Chain.int (D : Chain μ) (hA : Body A) (Y : E →ₗ[ℝ] ℝ) :
    Integrable (D.density A Y) μ := by
  obtain ⟨X,h⟩ := exposed_exists hA.compact hA.nonempty Y
  obtain ⟨M,hM⟩ := hA.compact.exists_bound_of_continuousOn
    (continuous_fst (X:=ℝ) (Y:=ℝ)).continuousOn
  have hm (x) (hx : x∈A) : |x.1| ≤ |M| :=
    (hM x hx).trans (le_abs_self _)
  have hc : Continuous (roof A Y) := by
    apply LipschitzWith.continuous (K:=⟨|M|,abs_nonneg M⟩)
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq,Real.dist_eq]
    exact roof_diff h hm p q
  have hi := (D.mass.norm.const_mul |roof A Y 0|).add (D.moment.norm.const_mul |M|)
  apply hi.mono'
  · exact (hc.measurable.comp D.meas).aestronglyMeasurable.mul D.mass.aestronglyMeasurable
  filter_upwards with ω
  have hu := roof_diff h hm (D.τ ω) 0
  rw [sub_zero] at hu
  have hv : |roof A Y (D.τ ω)| ≤ |roof A Y 0|+|M| * |D.τ ω| := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
      le_abs_self (roof A Y 0),neg_le_abs (roof A Y 0)]
  simp only [density,Pi.add_apply,Real.norm_eq_abs,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right hv (abs_nonneg (D.m ω))]

end Planar.LP
