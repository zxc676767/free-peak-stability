import Z7DDefs

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k i : ℕ} {c γ d a u v D : ℝ}


private theorem noise_mom : Moments CX.noise (fun e => e-1) 1 (2*1) := by
  rw [← JA.law_one]
  exact JA.moments one_pos

private theorem cubic_bound (x y : ℝ) :
    |x+y|^3 ≤ 8*(|x|^3+|y|^3) := by
  rcases le_total |x| |y| with h|h
  · have h₁ := pow_le_pow_left₀ (abs_nonneg (x+y))
      ((abs_add_le x y).trans (by linarith only [h] : |x|+|y| ≤ 2*|y|)) 3
    linarith only [h₁,pow_nonneg (abs_nonneg x) 3]
  have h₁ := pow_le_pow_left₀ (abs_nonneg (x+y))
    ((abs_add_le x y).trans (by linarith only [h] : |x|+|y| ≤ 2*|x|)) 3
  linarith only [h₁,pow_nonneg (abs_nonneg y) 3]

theorem lat_three (hc : c < 1) (hd : 0 ≤ d) (γ : ℝ) (k : ℕ) :
    Integrable (fun e => lat c γ d k e ^ 3) CX.noise := by
  have hj : Integrable (fun e => 8*(|c|^3*|(e-1)^3|+(|k*γ| * d)^3)) CX.noise :=
    ((noise_mom.three.abs.const_mul _).add (integrable_const _)).const_mul _
  apply hj.mono' ((lat_meas _ _ _ _).pow_const _).aestronglyMeasurable
  filter_upwards [CX.noise_nonneg] with e he
  rw [Real.norm_eq_abs,abs_pow,lat]
  refine (cubic_bound _ _).trans ?_
  rw [abs_mul,abs_mul,mul_pow,abs_pow]
  gcongr
  exact centered_bound hc hd he

theorem lat_moments (hc : c < 1) (hd : 0 ≤ d) (γ : ℝ) (k : ℕ) :
    Moments CX.noise (lat c γ d k) (latV c γ d k) (latA c γ d k) := by
  have i₁ := noise_mom.one.const_mul c
  have i₂ := ((L_int hc hd).sub (integrable_const (M c d))).const_mul (k*γ)
  have e₂ : (fun e => lat c γ d k e ^ 2) =
      fun e => c^2*(e-1)^2 + (2*k*c*γ)*((e-1)*(L c d e-M c d)) +
        ((k:ℝ)^2*γ^2)*(L c d e-M c d)^2 := by
    funext e; unfold lat;ring
  have j₁ := noise_mom.two.const_mul (c^2)
  have j₂ := (covL_int hc hd).const_mul (2*k*c*γ)
  have j₃ := (varL_int hc hd).const_mul ((k:ℝ)^2*γ^2)
  refine ⟨lat_meas _ _ _ _,i₁.add i₂,?_,lat_three hc hd γ k,?_,?_,rfl⟩
  · rw [e₂]
    exact (j₁.add j₂).add j₃
  · unfold lat
    erw [integral_add i₁ i₂,integral_const_mul,integral_const_mul,noise_mom.mean,
      integral_sub (L_int hc hd) (integrable_const _),integral_const,measureReal_univ_eq_one,
      one_smul,M]
    ring
  erw [e₂,integral_add (j₁.add j₂) j₃,integral_add j₁ j₂,
    integral_const_mul,integral_const_mul,integral_const_mul,noise_mom.variance]
  rw [mul_one]
  rfl

end Planar.Z7P
