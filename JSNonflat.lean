import JSCurvature
import JSBudget
import HISquare

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- A positive lower bound at the square-root scale forces a definite
part of the variance deficit to be present in the secant mismatch.
Thus the constant-term contribution cannot saturate the whole budget. -/
theorem nonflat (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hq : QuantitativeBM n) {A : ℝ} (ha : 0<A) :
    ∃ b ∈ Ioo (0:ℝ) 1, ∀ᶠ f in near n s,
      A*Real.sqrt (V.errorV s f) ≤ FP.dist s f →
      b*V.errorV s f ≤ mismatch s u v f ∧
      V.coeff n s*offsetF s u v f^(n+1) ≤ (1-b)*V.errorV s f := by
  obtain ⟨C,hC,hC'⟩ := curvature_upper hn hs h hq
  let d := A/(2*C)
  have hd : 0<d := by dsimp [d];positivity
  let b := min (1/2) (d^2/2)
  have hb : 0<b := lt_min (by norm_num) (by positivity)
  have hle : b≤d^2/2 := min_le_right _ _
  have hlt : b<1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨b,⟨hb,hlt⟩,?_⟩
  have ht := (error_limit n s).sqrt
  rw [Real.sqrt_zero] at ht
  filter_upwards [near_data n s,hC',ht.eventually (eventually_lt_nhds hd),
    isLittleO_iff.mp (budget hn hs h) hb] with f hf hc he hw
  intro hp
  have hm := hp.trans hc
  have hl : 2*C*d=A := mul_div_cancel₀ _ (by positivity)
  rw [← hl] at hm
  have he' : Real.sqrt (V.errorV s f) < d := he
  have hs' : d*Real.sqrt (V.errorV s f) ≤ Real.sqrt (mismatch s u v f) := by
    apply le_of_mul_le_mul_left _ hC
    have ha' := mul_le_mul_of_nonneg_right he'.le (Real.sqrt_nonneg (V.errorV s f))
    rw [← sq,Real.sq_sqrt hf.2.le] at ha'
    linarith only [hm,mul_le_mul_of_nonneg_left ha' hC.le]
  have hsq := pow_le_pow_left₀ (mul_nonneg hd.le (Real.sqrt_nonneg _)) hs' 2
  rw [mul_pow,Real.sq_sqrt hf.2.le,Real.sq_sqrt
    (show 0≤mismatch s u v f from delta_nn _ _ _ _ _)] at hsq
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le] at hw
  have hbd := mul_le_mul_of_nonneg_right hle hf.2.le
  constructor
  · linarith only [hsq,hbd,mul_pos hb hf.2]
  linarith only [hsq,hbd,(abs_le.mp hw).2]

theorem sqrt_order (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (hq : QuantitativeBM n) :
    FP.modulus n s =Θ[𝓝[>] (0:ℝ)] Real.sqrt := by
  obtain ⟨B,hB,hb⟩ := HI.sharp_lower hn hs
  obtain ⟨C,_,hc⟩ := global_modulus (by omega) hs hq
  constructor
  · refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin,hb] with ε he hl
    have hp := (mul_nonneg hB.le (Real.sqrt_nonneg ε)).trans hl
    rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hc ε (show 0<ε from he).le
  refine isBigO_iff.mpr ⟨B⁻¹,?_⟩
  filter_upwards [hb] with ε hl
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg ε),Real.norm_eq_abs,le_inv_mul_iff₀ hB]
  exact hl.trans (le_abs_self _)

end Planar.JS
