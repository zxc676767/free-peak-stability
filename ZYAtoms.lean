import QCResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZY
open Dimension NP NJ OP
variable {n : ℕ} {K : Set (Space n)} {F : Dir n → ℝ} {t : ℝ}


theorem two_values (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : MemLp F 2 (σ n)) (hm : (∫ ω, power K ω * F ω ∂σ n)=0)
    (_ht : 1≤t) (ht' : ∀ᵐ ω ∂σ n, F ω=t ∨ F ω= -1) (b : ℝ) :
    (t+1)*QC.cost K F b 0 = (volume.real K*n)*(|t-b|+t*|(-1:ℝ)-b|) := by
  obtain ⟨hi,he⟩ := power_mass hn hk hz
  have h := QC.rate_int hk hz hf
  rw [QC.cost,←integral_const_mul,←he]
  have hh := integral_add (hi.mul_const (|t-b|+t*|(-1:ℝ)-b|))
    (h.mul_const (|t-b|-|(-1:ℝ)-b|))
  rw [integral_mul_const,integral_mul_const,hm,zero_mul,add_zero] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards [ht'] with ω hω
  simp only [map_zero,add_zero]
  rcases hω with hω|hω <;> rw [hω] <;> ring

theorem scalar (_ht : 1≤t) (b : ℝ) :
    t+1+(t-1)*|(-1:ℝ)-b| ≤ |t-b|+t*|(-1:ℝ)-b| := by
  linarith only [le_abs_self (t-b),neg_le_abs ((-1:ℝ)-b)]

end Planar.ZY

