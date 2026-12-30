import Z9RMeasure
import Z9ROrder
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}


/-- Unscaled information and its exponential lift are both dominated by
Lebesgue measure plus a single unit atom at zero. Their weighted determinant
estimate includes a possible initial atom and a terminal plateau. -/
theorem information_pair (hn : 0 < n) (hf : Law 0 f) :
    ∃ p q : ℝ → ℝ, Measurable p ∧ Measurable q ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      (sampling f).map (information f) = base.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      Z8F.law f = base.withDensity (fun x => ENNReal.ofReal (q x)) ∧
      (∀ s t : ℝ, s ≤ t → (t-s)*p s*p t ≤ (n:ℝ)*(p s*q t-p t*q s)) := by
  obtain ⟨R,h⟩ := profile hn hf
  exact ⟨weight f R,Z8F.rho f,h.w_meas,Z8F.rho_meas hf,h.w_nn,Z8F.rho_nn f,
    h.weight_law hn hf,rho_law hf,h.order hn⟩

#print axioms information_pair
end Planar.Z9R
