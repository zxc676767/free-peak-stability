import KLArea

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

/-- One chart of a nonnegative finite measure of outer normals.
The signed vertical component is measured in units of one. -/
structure Chain (μ : Measure Ω) where
  τ : Ω → ℝ
  m : Ω → ℝ
  c : ℝ
  meas : Measurable τ
  nn : ∀ᵐ ω ∂μ, 0 ≤ m ω
  mass : Integrable m μ
  moment : Integrable (fun ω => τ ω * m ω) μ

namespace Chain
variable (D : Chain μ) {g : Ω → ℝ}

def cut (g : Ω → ℝ) (p : ℝ) := {ω | p < D.τ ω}.indicator g
def tail (g : Ω → ℝ) (p : ℝ) := ∫ ω, D.cut g p ω ∂μ
def x := D.tail D.m
def y (p : ℝ) := D.c + D.tail (fun ω => D.τ ω * D.m ω) p
def width := ∫ ω, D.m ω ∂μ
def tip := D.c + ∫ ω, D.τ ω * D.m ω ∂μ

theorem cut_int (hg : Integrable g μ) (p : ℝ) : Integrable (D.cut g p) μ :=
  hg.indicator (measurableSet_lt measurable_const D.meas)

theorem cut_eval (g : Ω → ℝ) (p : ℝ) (ω : Ω) :
    D.cut g p ω = if p < D.τ ω then g ω else 0 := by
  simp [cut,indicator]

theorem cut_bound (g : Ω → ℝ) (p : ℝ) (ω : Ω) : ‖D.cut g p ω‖ ≤ ‖g ω‖ := by
  rw [cut_eval]
  split <;> simp

theorem tail_pos (hg : Integrable g μ) :
    Tendsto (fun n : ℕ => D.tail g n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => D.tail g n) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖g ω‖)
      (fun n => (D.cut_int hg n).aestronglyMeasurable) hg.norm
      (fun n => Eventually.of_forall (D.cut_bound g n))
    apply Eventually.of_forall
    intro ω
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D.τ ω))]
      with n hn
    exact ((D.cut_eval g n ω).trans (if_neg (not_lt.mpr hn))).symm
  simpa only [integral_zero] using ht

theorem tail_neg (hg : Integrable g μ) :
    Tendsto (fun n : ℕ => D.tail g (-(n:ℝ))) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun ω => ‖g ω‖)
    (fun n => (D.cut_int hg (-(n:ℝ))).aestronglyMeasurable) hg.norm
    (fun n => Eventually.of_forall (D.cut_bound g (-(n:ℝ))))
  apply Eventually.of_forall
  intro ω
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-D.τ ω))]
    with n hn
  exact ((D.cut_eval g (-(n:ℝ)) ω).trans (if_pos (neg_lt.mp hn))).symm

theorem x_range (p : ℝ) : D.x p ∈ Icc (0:ℝ) D.width := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [D.nn] with ω h
    rw [cut_eval]
    split <;> simp [h]
  apply integral_mono_ae (D.cut_int D.mass p) D.mass
  filter_upwards [D.nn] with ω h
  rw [cut_eval]
  split <;> simp [h]
end Chain

end Planar.LP
