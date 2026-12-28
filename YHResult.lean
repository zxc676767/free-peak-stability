import YHQuantile
import YHSign

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

/-- Normalized signed first moment of the centered reciprocal clock. -/
def price (n : ℕ) (s c : ℝ) :=
  (∫ y in Ioi 0, w n s y * (sign n s c y*((T s y)⁻¹-q n s)))/FG.J n s 0

private theorem price_fn (hn : 0<n) (s c : ℝ) :
    EqOn (fun y => w n s y * (sign n s c y*((T s y)⁻¹-q n s)))
      (fun y => signed n s (q n s) y * sign n s c y) (Ioi 0) := by
  intro y hy
  dsimp only [signed]
  rw [←w_inv hn s hy]
  ring

theorem price_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    IntegrableOn (fun y => w n s y * (sign n s c y*((T s y)⁻¹-q n s))) (Ioi 0) :=
  (mul_sign_int (signed_int hs (q n s)) n s c).congr_fun
    (price_fn hn s c).symm measurableSet_Ioi

theorem price_integral (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    (∫ y in Ioi 0, w n s y * (sign n s c y*((T s y)⁻¹-q n s))) =
      price n s c * FG.J n s 0 := by
  rw [price,div_mul_cancel₀ _ (FG.J_pos hs).ne']

theorem price_formula (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    price n s c=2*w n s (b n s c)/(n:ℝ)/FG.J n s 0 := by
  have hi := w_int (smaller hs (Nat.sub_le n 1))
  have hj : IntegrableOn (fun y => q n s*w n s y) (Ioi 0) := (w_int hs).const_mul (q n s)
  rw [price,setIntegral_congr_fun measurableSet_Ioi (price_fn hn s c),
    mul_sign_integral hs hc (signed_int hs _)]
  congr 1
  unfold signed
  rw [integral_sub (hi.mono_set Ioc_subset_Ioi_self) (hj.mono_set Ioc_subset_Ioi_self),
    integral_sub hi hj,integral_const_mul,integral_const_mul,mass,mass,q,
    eq_div_iff (by positivity : (n:ℝ)≠0)]
  have h₁ := w_primitive hn s (b_pos hs hc)
  have h₂ := w_step hn hs
  field_simp
  linarith only [h₁,h₂]

theorem price_zero (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    price n s 0=spread n s/FG.J n s 0 := by
  rw [price_formula hn hs ⟨neg_one_lt_zero,zero_lt_one⟩,b_zero hs,spread_formula hn hs]

theorem price_pos (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    0<price n s c := by
  rw [price_formula hn hs hc]
  exact div_pos (div_pos (mul_pos two_pos (w_pos _ _ (b_pos hs hc))) (by positivity)) (FG.J_pos hs)

theorem price_cont (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ContinuousOn (price n s) (Ioo (-1:ℝ) 1) := by
  have ht : ContinuousOn (fun c => 2*w n s (b n s c)/(n:ℝ)/FG.J n s 0) (Ioo (-1:ℝ) 1) :=
    ((continuousOn_const.mul ((w_cont n s).comp_continuousOn
      (b_cont hs))).div_const _).div_const _
  exact ht.congr (fun _ hc => price_formula hn hs hc)

end Planar.YH
