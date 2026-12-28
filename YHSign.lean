import YHBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

/-- The positive sign is on the lower side since the reciprocal clock decreases. -/
def sign (n : ℕ) (s c y : ℝ) := if y<b n s c then (1:ℝ) else -1

theorem sign_meas (n : ℕ) (s c : ℝ) : Measurable (sign n s c) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

theorem abs_sign (n : ℕ) (s c y : ℝ) : |sign n s c y|=1 := by
  unfold sign
  split <;> simp

theorem sign_abs (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hy : 0<y) :
    sign n s c y*((T s y)⁻¹-a n s c) = |(T s y)⁻¹-a n s c| := by
  have hv := T_pos s (b_pos hs hc)
  have hu := T_pos s hy
  unfold sign a
  split
  next h => rw [one_mul,abs_of_pos (sub_pos.mpr ((inv_lt_inv₀ hv hu).mpr (T_strict s h)))]
  next h =>
    have h₀ := (inv_le_inv₀ hu hv).mpr ((T_strict s).monotone (le_of_not_gt h))
    rw [neg_one_mul,abs_of_nonpos (sub_nonpos.mpr h₀)]

theorem mul_sign_int {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) (n : ℕ) (s c : ℝ) :
    IntegrableOn (fun y => f y*sign n s c y) (Ioi 0) := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul (sign_meas n s c).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [Real.norm_eq_abs,abs_mul,abs_sign,mul_one,le_refl]

theorem mul_sign_integral (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) :
    (∫ y in Ioi 0, f y * sign n s c y) =
      2*(∫ y in Ioc 0 (b n s c), f y) - ∫ y in Ioi 0, f y := by
  have ht := b_pos hs hc
  have h₁ : (∫ y in Ioc 0 (b n s c), f y*sign n s c y) =
      ∫ y in Ioc 0 (b n s c), f y := by
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    change f y*sign n s c y=f y
    rw [sign,if_pos hy.2,mul_one]
  have h₂ : (∫ y in Ioi (b n s c), f y*sign n s c y) =
      -(∫ y in Ioi (b n s c), f y) := by
    rw [←integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change f y*sign n s c y= -f y
    rw [sign,if_neg (not_lt.mpr (le_of_lt hy)),mul_neg_one]
  rw [XT.split ht (mul_sign_int hi n s c),h₁,h₂,XT.split ht hi]
  ring

theorem sign_int (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    IntegrableOn (fun y => w n s y * sign n s c y) (Ioi 0) :=
  mul_sign_int (w_int hs) _ _ _

theorem sign_integral (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    (∫ y in Ioi 0, w n s y * sign n s c y) = c * FG.J n s 0 := by
  rw [mul_sign_integral hs hc (w_int hs),b_mass hs hc,mass]
  ring

theorem mean_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    IntegrableOn (fun y => w n s y * (T s y)⁻¹) (Ioi 0) := by
  refine (w_int (smaller hs (Nat.sub_le n 1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (w_inv hn s hy).symm

theorem mean_integral (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    (∫ y in Ioi 0, w n s y * (T s y)⁻¹) = q n s * FG.J n s 0 := by
  have h : EqOn (fun y => w n s y * (T s y)⁻¹) (w (n-1) s) (Ioi 0) :=
    fun _ hy => w_inv hn s hy
  rw [setIntegral_congr_fun measurableSet_Ioi h,mass,q,div_mul_eq_mul_div,
    eq_div_iff (by positivity : (n:ℝ)≠0),mul_comm (FG.J _ _ _)]
  exact w_step hn hs

end Planar.YH
