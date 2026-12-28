import IIRWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

theorem defect_l1 (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C)
    (ht : PR.Solid T) (hw : 0∈interior T) (δ : ℝ) (hf : Integrable F (σ n)) :
    |defect K C T δ F| ≤ (∫ ω, |(power T ω-power C ω)/δ-
      (n:ℝ)*power K ω*F ω| ∂σ n)/(n:ℝ) := by
  obtain ⟨ht₁,ht₂⟩ := power_mass hn ht hw
  obtain ⟨hs₁,hs₂⟩ := power_mass hn hs hz
  have he : (∫ ω, (power T ω-power C ω)/δ-(n:ℝ)*power K ω*F ω ∂σ n) =
      -defect K C T δ F*(n:ℝ) := by
    simp only [mul_assoc]
    have hj : Integrable (fun ω => (power T ω-power C ω)/δ) (σ n) := (ht₁.sub hs₁).div_const δ
    rw [integral_sub hj ((IIR.weighted hk hi hf).const_mul (n:ℝ)),
      integral_const_mul,integral_div,integral_sub ht₁ hs₁,ht₂,hs₂,defect]
    ring
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b:=|(∫ ω, (power T ω-power C ω)/δ-(n:ℝ)*power K ω*F ω ∂σ n)|) ?_ ?_
  · rw [he,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  exact abs_integral_le_integral_abs

/-- Signed first variation of volume from the L¹ power expansion.
A Hausdorff convergence rate for the comparison sequence is unnecessary. -/
theorem volume_derivative {U : ℕ → Set (Space n)} (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : OQ.Near K S)
    (hu : ∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j))
    (_hd : ∀ j, 0<d j) (hf : Integrable F (σ n))
    (he : Tendsto (fun j => ∫ ω, price K (S j) (U j) (d j) F ω ∂σ n) atTop (𝓝 0)) :
    Tendsto (fun j => (volume.real (U j)-volume.real (S j))/d j) atTop
      (𝓝 (∫ ω, power K ω*F ω ∂σ n)) := by
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  have hl := he.div_const (n:ℝ)
  rw [zero_div] at hl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hu,hss,hl.eventually_lt_const hε] with j hj hj' h
  rw [Real.dist_eq,abs_sub_comm]
  exact (defect_l1 hn hk hi (hs j) hj'.1 hj.1 hj.2 (d j) hf).trans_lt h

end Planar.IAC
