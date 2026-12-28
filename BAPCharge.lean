import ICZPrice
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {s c b y : ℝ} {A K U V W : Set (Space n)}

/-- Dilation of the contact window at height y, truncated at one. -/
def clip (s b y : ℝ) := min 1 (T s b/T s y)

theorem clip_mem (hb : 0<b) (hy : 0<y) : clip s b y ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (div_pos (T_pos s hb) (T_pos s hy)),min_le_left ..⟩

theorem clip_meas (s b : ℝ) : Measurable (clip s b) := by
  unfold clip
  exact measurable_const.min (measurable_const.div (T_continuous s).measurable)

theorem clip_int (hs : 0<1+(n:ℝ)*s) (hb : 0<b) :
    IntegrableOn (fun y => w n s y * clip s b y^n) (Ioi 0) := by
  have hi := w_int hs
  refine hi.mono' (hi.aestronglyMeasurable.mul
    (((clip_meas s b).pow_const n).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have ht := clip_mem (s:=s) hb hy
  have hw := w_pos n s hy
  simp only [Real.norm_eq_abs,abs_of_pos (mul_pos hw (pow_pos ht.1 _))]
  exact mul_le_of_le_one_right hw.le (pow_le_one₀ ht.1.le ht.2)

theorem clip_mass (hs : 0<1+(n:ℝ)*s) (hb : 0<b) :
    (∫ y in Ioi 0, w n s y * clip s b y^n) = massTo n s b+w n s b := by
  rw [XT.split hb (clip_int hs hb)]
  congr 1
  · unfold massTo
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have h := (one_le_div (T_pos s hy.1)).mpr ((T_strict s).monotone hy.2)
    simp only [clip,min_eq_left h,one_pow,mul_one]
  have he : EqOn (fun y => w n s y * clip s b y^n)
      (fun y => Real.exp (-y)*(T s b)^n) (Ioi b) := by
    intro y hy
    have hp := T_pos s (hb.trans hy)
    have h := (div_le_one hp).mpr (T_strict s hy).le
    simp only [w,clip,min_eq_right h,div_pow,mul_assoc,mul_div_cancel₀ _ (pow_pos hp n).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_mul_const,integral_exp_neg_Ioi]
  rfl

def charge (k : ℕ) (s c b y : ℝ) :=
  2*(w k s y * clip s b y^k)-(1+c)*w k s y

theorem charge_int (hs : 0<1+(n:ℝ)*s) (c : ℝ) (hb : 0<b) :
    IntegrableOn (charge n s c b) (Ioi 0) :=
  ((clip_int hs hb).const_mul _).sub ((w_int hs).const_mul _)

theorem charge_total (hs : 0<1+(n:ℝ)*s) (c : ℝ) (hb : 0<b) :
    (∫ y in Ioi 0, charge n s c b y) =
      2*(massTo n s b+w n s b)-(1+c)*FG.J n s 0 := by
  unfold charge
  rw [integral_sub ((clip_int hs hb).const_mul _) ((w_int hs).const_mul _),
    integral_const_mul,integral_const_mul,clip_mass hs hb,XT.mass]

theorem charge_zero (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    (∫ y in Ioi 0, charge n s c (bStar n s c) y) = 0 := by
  rw [charge_total hs c (bStar_pos hn hs hc),bStar_mass hn hs hc]
  ring

/-- The dimension-n charge cancels. Its codimension-one counterpart
records exactly the starred price. -/
theorem charge_price (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    (∫ y in Ioi 0, charge (n-1) s c (bStar n s c) y) =
      priceStar n s c * FG.J n s 0 := by
  have hn' : 0<n := by omega
  have hp := bStar_pos hn hs hc
  rw [charge_total (smaller hs (Nat.sub_le n 1)) c hp,priceStar_formula hn hs hc,
    div_mul_cancel₀ _ (FG.J_pos hs).ne']
  apply mul_left_cancel₀ (by positivity : (n:ℝ)≠0)
  have hb := bStar_mass hn hs hc
  unfold massTo at hb ⊢
  linear_combination 2*(w_primitive hn' s hp)+2*(1+(n:ℝ)*s)*hb-(1+c)*(w_step hn' hs)

end Planar.BAP
