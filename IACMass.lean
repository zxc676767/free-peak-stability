import IACBound
import QCGap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

/-- Signed first variation error, expressed solely with volumes. -/
def defect (K C T : Set (Space n)) (δ : ℝ) (F : Dir n → ℝ) : ℝ :=
  (∫ ω, power K ω*F ω ∂σ n) - (volume.real T-volume.real C)/δ

theorem mass_bound [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C)
    (ht : PR.Solid T) (hw : 0∈interior T) (hd : 0<δ)
    (hc : Controlled C (adjoin T x) K M ε)
    (hb : ∀ᵐ ω ∂σ n, supVal T (nu C 0 ω) ≤ 1+δ*F ω)
    (hf : MemLp F 2 (σ n)) (hv : Integrable (violation C x δ F) (σ n)) :
    (n:ℝ)*(volume.real (adjoin T x \ T)/δ) ≤
    (n:ℝ)*defect K C T δ F + ε*(∫ ω, |F ω| ∂σ n) + M*(∫ ω, violation C x δ F ω ∂σ n) := by
  have hp := solid ht x
  obtain ⟨hp₁,hp₂⟩ := power_mass hn hp (interior_mono (left T x) hw)
  obtain ⟨hc₁,hc₂⟩ := power_mass hn hs hz
  have h₁ := (QC.rate_int hk hi hf).const_mul (n:ℝ)
  have h₂ := (hf.integrable (by norm_num)).abs.const_mul ε
  have h₃ := hv.const_mul M
  have h₁₂ : Integrable (fun ω => (n:ℝ)*(power K ω*F ω)+ε*|F ω|) (σ n) := h₁.add h₂
  have h : (∫ ω, (power (adjoin T x) ω-power C ω)/δ ∂σ n) ≤
      ∫ ω, (n:ℝ)*(power K ω*F ω)+ε*|F ω|+M*violation C x δ F ω ∂σ n := by
    refine integral_mono_ae ((hp₁.sub hc₁).div_const δ) (h₁₂.add h₃) ?_
    filter_upwards [sphere_touch hs hz,hb] with ω hω hω'
    rw [←mul_assoc]
    exact point_bound hs hz ht hw hd hc hω hω'
  rw [integral_div,integral_sub hp₁ hc₁,hp₂,hc₂,integral_add h₁₂ h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at h
  rw [defect,measureReal_diff (left T x) ht.compact.measurableSet hp.compact.measure_lt_top.ne]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Planar.IAC
