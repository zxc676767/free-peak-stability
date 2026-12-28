import JYClips
import JYLift
import JYPeak

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

/-- The unlifted likelihood-ratio representation of Section 5. The mixing
variable u is a likelihood height, so its positive weights are the masses
of the initial intervals. The measure at u = 0 records the plateau. -/
theorem likelihood_mixture (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    let R := radius s f
    let g := ell n s R
    let μ := U_law n s
    let π := prior s f
    let P := kernel s f
    Tendsto R (𝓝[>] 0) (𝓝 (R 0)) ∧
    (∀ t ∈ BP.interval s, g t = moment n (T s) 0 * (R t/t)^(n-1) * MT.rd R t) ∧
    (∀ t, 0 ≤ g t) ∧ AntitoneOn g (BP.interval s) ∧
    (sampling f).map (cost s f) = ENNReal.ofReal (R 0 ^ n) • Measure.dirac 0 +
      μ.withDensity (fun t => ENNReal.ofReal (g t)) ∧
    IsProbabilityMeasure π ∧ Measurable P ∧ (∀ u, IsProbabilityMeasure (P u)) ∧
    P 0 = Measure.dirac 0 ∧
    (∀ u > 0, let a := sSup (cap g u)
      (weight μ g u = 0 ∧ P u = Measure.dirac 0) ∨
      (weight μ g u = 1 ∧ P u = μ) ∨
      (a ∈ BP.interval s ∧ weight μ g u = ENNReal.ofReal (TL.F n s a) ∧
        P u = HR.given μ (Iic a))) ∧
    (sampling f).map (cost s f) = π.bind P ∧
    (sampling f).map (information f) = π.bind (fun u => (P u).map (BP.time s)) ∧
    ((sampling f).prod CX.noise).map (Z (information f)) =
      π.bind (fun u => ((P u).prod CX.noise).map (Z (BP.time s))) ∧
    Integrable (componentMean s f) π ∧
    (∫ u, Center.mu n s - componentMean s f u ∂π) = Center.mu n s - BL.mean f := by
  have hr := MT.law_adm hf hn
  exact ⟨radius_right hf hn,fun _ ht => if_pos ht,ell_nn hr hs,ell_anti hr hs,
    likelihood hf hn hs,prior_prob hf hn hs,kernel_meas _ _,kernel_prob hn hs f,
    component_zero _ _,fun _ hu => initial hr hn hs hu,mixture hf hn hs,
    time_mixture hf hn hs,lifted_mixture hf hn hs,(aggregate_mean hf hn hs).1,
    aggregate_deficit hf hn hs⟩

end Planar.JY
