import BPNormalizer
import BPSumLaw
import BPPolynomial

/-! The normalized linear profile, product and integral for J, and transform in Section 2. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

/-- The radius on the original scale t. Its transformed arc is R₀ ∘ T. -/
def R₀ (n : ℕ) (s t : ℝ) := (moment n (T s) 0) ^ (-(1/(n:ℝ))) * t

theorem R₀_power (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (t : ℝ) :
    R₀ n s t ^ n = t^n / moment n (T s) 0 := by
  have hm := (mass_pos (T_arc s) hs).le
  rw [R₀,mul_pow,Real.rpow_neg hm,inv_pow,rroot hm hn,div_eq_inv_mul]

theorem ref_var (hs : 0 < 1+(n:ℝ)*s) : var n (T s) = sigma2 n s := by
  have h := ref_integrals hs 2
  dsimp only at h
  rw [BL.p_square (W_measurable n s) (Ref.W_integrable hs) (Ref.W_second_integrable hs),
    (Ref.W_second hs).2,Ref.W_mean hs] at h
  rw [var,ref_avg hs,← mul_div_mul_left _ _ (tilted_exact hs).1.ne',ref_mass hs,h,div_one]
  ring

theorem normalized_reference (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Arc s (R₀ n s ∘ T s) ∧ moment n (R₀ n s ∘ T s) 0 = 1 ∧
    avg n (R₀ n s ∘ T s) = Center.mu n s ∧ var n (R₀ n s ∘ T s) = sigma2 n s ∧
    ∀ y > 0, p (cube n) (W n s) y = Real.exp (-y) * R₀ n s (T s y)^n := by
  have hm := mass_pos (T_arc s) hs
  have hp := Real.rpow_pos_of_pos hm (-(1/(n:ℝ)))
  refine ⟨(T_arc s).mul hp,?_,(avg_scale n (T s) hp).trans (ref_avg hs),
    (var_scale n (T s) hp).trans (ref_var hs),fun y hy => ?_⟩
  · simp only [Function.comp_def,R₀]
    rw [moment_scale,Real.rpow_neg hm.le,inv_pow,rroot hm.le hn,inv_mul_cancel₀ hm.ne']
  · rw [p₀_formula hs hy,R₀_power hn hs,mul_div_assoc]

/-- Both integral expressions, the finite product, and the reference Laplace transform. -/
theorem reference_formulas (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    let J := ∫ y in Ioi (0:ℝ), Real.exp (-y) * T s y ^ n
    J = (n:ℝ) * (∫ t in interval s, t^(n-1)*psi s t) ∧
    J = (n.factorial:ℝ) / (∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)) ∧
    ∀ u ≥ 0, (∫ z, Real.exp (-u*Z (W n s) z) ∂(cube n).prod noise) =
      ∏ j ∈ Finset.Icc 0 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s+u) := by
  have he : (∫ y in Ioi (0:ℝ), Real.exp (-y) * T s y ^ n) = moment n (T s) 0 := by
    simp only [moment,pow_zero,mul_one]
  exact ⟨he.trans (J_integral hn hs).2,he.trans (J_product hs),fun _ hu => Z₀_laplace hn hs hu⟩

end Planar.BP

