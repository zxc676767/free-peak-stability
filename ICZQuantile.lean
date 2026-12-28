import ICZLaw
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


/-- The reciprocal score on the product measure, with the strict threshold
consistent with the sign convention in YH. -/
def score (n : ℕ) (s c x : ℝ) : ℝ := if aStar n s c < x then 1 else -1

theorem score_meas (n : ℕ) (s c : ℝ) : Measurable (score n s c) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem score_abs (n : ℕ) (s c x : ℝ) : |score n s c x|=1 := by
  unfold score
  split <;> simp

theorem score_sign (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hy : 0<y) :
    score n s c (factor n s * (T (s/(1+s)) y)⁻¹) =
      sign (n-1) (s/(1+s)) c y := by
  simp only [score,aStar,YH.a,sign,mul_lt_mul_iff_of_pos_left (factor_pos hn hs),
    inv_lt_inv₀ (T_pos _ (b_pos (reduced_pos hn hs) hc)) (T_pos _ hy),(T_strict _).lt_iff_lt]

theorem bStar_pos (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    0 < bStar n s c := div_pos (b_pos (reduced_pos hn hs) hc) (scale_pos hn hs)

theorem scale_b (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    (1+s)*bStar n s c = b (n-1) (s/(1+s)) c := by
  rw [bStar,mul_div_cancel₀ _ (scale_pos hn hs).ne']

theorem aStar_eq (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    aStar n s c = invRad n (T s (bStar n s c)) := by
  rw [aStar,YH.a,←scale_inv n (scale_pos hn hs),scale_b hn hs]

theorem score_radius (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    {x : ℝ} (hx : 0<x) :
    score n s c (invRad n x) = if x < T s (bStar n s c) then 1 else -1 := by
  have hp : 0<((n:ℝ)-1)/n := div_pos (sub_pos.mpr (by exact_mod_cast hn)) (by positivity)
  simp only [score,aStar_eq hn hs,invRad,
    div_lt_div_iff_of_pos_left hp (T_pos _ (bStar_pos hn hs hc)) hx]

theorem star_score (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    star n s (score n s c) = c := by
  have h := reduced_pos hn hs
  rw [star_law hn hs (score_meas n s c) (a:=1) (b:=0)
    (fun _ _ => by simp [score_abs])]
  refine (div_eq_iff (FG.J_pos h).ne').mpr ?_
  rw [←sign_integral h hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [score_sign hn hs hc hy]

theorem star_price (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    star n s (fun x => score n s c x * (x - q n s)) = priceStar n s c := by
  have h := reduced_pos hn hs
  have hbound (x : ℝ) (hx : 0<x) : |score n s c x * (x-q n s)| ≤ |q n s| + 1*x := by
    rw [abs_mul,score_abs,one_mul,one_mul,add_comm]
    simpa only [abs_of_pos hx] using abs_sub x (q n s)
  rw [star_law hn hs ((score_meas n s c).mul (measurable_id'.sub_const _)) hbound,priceStar,
    YH.price,←mul_div_assoc,←integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [score_sign hn hs hc hy,←mean_eq hn hs]
  ring

end Planar.ICZ
