import BBXAxis
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}

variable {r u d : ℝ}

def resid (ε η β : ℝ) (x : Space n) (f : NP.Dual n) :=
  width n η-f x-β*(width n ε-f (mark n ε))

def row (n : ℕ) (s c a r : ℝ) :=
  max r 0 * price n s (-c) + max (-r) 0 * a

def totalCost (s ε η c β : ℝ) (x : Space n) (a : ℝ) :=
  side n ε * (∑ i, unitPair n s ε c β x i) +
  area n ε * (row n s c a (resid ε η β x (total n)) +
    ordinary n s c (resid ε η β x (-total n)))

theorem canonical (he : ε<η) (n : ℕ) (s c a : ℝ) :
    totalCost s ε η c 1 (mark n ε) a =
       area n ε*(η-ε)*a+area n ε*(η-ε)*price n s c := by
  have hh (f : NP.Dual n) : resid ε η 1 (mark n ε) f = -(η-ε) := by
    unfold resid width;ring
  rw [totalCost,unit_zero,hh,hh,row,ordinary]
  simp only [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr he.le)),neg_neg,
    max_eq_left (sub_nonneg.mpr he.le)]
  ring

theorem row_bound (hp : 0≤price n s (-c)) (ha : 0≤a) (hu : a≤L)
    (hr : d-u≤ -r) (hw : 0≤u) : d*a-u*L ≤ row n s c a r := by
  have he := mul_le_mul_of_nonneg_right (hr.trans (le_max_left _ 0)) ha
  exact le_trans (by linarith only [he,mul_le_mul_of_nonneg_left hu hw] :
    d*a-u*L ≤ max (-r) 0*a)
    (le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) hp))

theorem diag (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (η β : ℝ) (x : Space n) :
    let d := η-ε
    let u := width n ε * dist n ε β x
    d-u ≤ -resid ε η β x (total n) ∧ d-u ≤ -resid ε η β x (-total n) := by
  intro d u
  have hw := width_pos hn hε
  obtain ⟨h₁,h₂⟩ := IP.diagonal (width_gt hn hε).le (β-1) (change n ε β x)
  have ht₁ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hw.le
  have ht₂ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hw.le
  rw [mul_add,mul_div_cancel₀ _ hw.ne',change_sum] at ht₁
  rw [mul_sub,mul_div_cancel₀ _ hw.ne',change_sum] at ht₂
  unfold d u dist resid width
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply]
  unfold width at ht₁ ht₂
  constructor <;> linarith only [ht₁,ht₂]

end Planar.BBX
