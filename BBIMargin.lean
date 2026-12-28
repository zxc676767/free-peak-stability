import BBUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BAV BBX YH ICZ
variable {ε η c d x y z : ℝ}

def Range (c : ℝ) :=
  108/1000 < price 3 0 c ∧ price 3 0 c < 181/1000

theorem margins (hε : ε∈Ioo (0:ℝ) 1) :
    0<side 3 ε ∧ 0<margin 3 (108/1000) (181/1000) ε := by
  have h₀ := hε.1
  have h₁ := sub_pos.mpr hε.2
  have he : ε^2 ≤ 1 := pow_le_one₀ h₀.le hε.2.le
  have hb := mul_nonneg h₁.le (show 0 ≤ 2+2*ε-ε^2 by linarith)
  norm_num [margin,side,area,width,Nat.factorial]
  constructor <;> nlinarith only [hb,he]

theorem fits (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance 3 0 c 0 1 1) (h₁ : Range c) (h₂ : Range (-c))
    (h₃ : priceStar 3 0 (-c)∈Ioo (108/1000:ℝ) (181/1000)) :
    Opt 3 (bill 0 ε η) ε (marked 3 0 ε η) := by
  have hn : 1<3 := by decide
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have hl : marked 3 0 ε η =
      area 3 ε*(η-ε)*priceStar 3 0 (-c)+area 3 ε*(η-ε)*price 3 0 (-c) := by
    rw [(scales hn hs hε.1 he).1,IDE.score_eq hn hs le_rfl zero_le_one zero_le_one hc hb,
      IDE.payoff];ring
  refine opt (YJ.flip hc) (pair_unique (n:=3) he (margins hε).2 hl ?_)
    (fun _ ht => (canonical_upper hn hs hε.1 he ht).1)
  intro β x
  rw [hl]
  exact linear_bound hn hε (margins hε).1 (by norm_num : (0:ℝ)<108/1000)
    (by simpa only [neg_neg] using h₁.1.le) h₂.1.le h₃.1.le h₂.2.le h₃.2.le η β x

theorem fits_plain (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance 3 0 c 0 2 0) (h₁ : Range c) (h₂ : Range (-c))
    :
    Opt 3 (plain 0 ε η) ε (unmarked 3 0 ε η) := by
  have hn : 1<3 := by decide
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have hl : unmarked 3 0 ε η =
      area 3 ε*(η-ε)*price 3 0 (-c)+area 3 ε*(η-ε)*price 3 0 (-c) := by
    rw [(scales hn hs hε.1 he).2,IDE.score_eq hn hs le_rfl (by norm_num) le_rfl hc hb,
      IDE.payoff];ring
  refine opt (YJ.flip hc) (pair_unique (n:=3) he (margins hε).2 hl ?_)
    (fun _ ht => (canonical_upper hn hs hε.1 he ht).2)
  intro β x
  rw [hl]
  exact linear_bound hn hε (margins hε).1 (by norm_num : (0:ℝ)<108/1000)
    (by simpa only [neg_neg] using h₁.1.le) h₂.1.le h₂.1.le h₂.2.le h₂.2.le η β x

end Planar.BBI
