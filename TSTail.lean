import TSPush

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA
abbrev mean0 (n : ℕ) (s : ℝ) := TF.referenceMean (interval s) n (weight s) (time s)
abbrev head (n : ℕ) (s z : ℝ) := TF.headMass (interval s) n (weight s) z
abbrev cost (n : ℕ) (s z : ℝ) := TF.tailCost (interval s) n (weight s) (time s) z
def std (n : ℕ) (s z : ℝ) := (time s z-center n s)/tau n s

theorem head_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hz : z ∈ interval s) :
    head n s z = height n s * ∫ x in Iic (std n s z), shape n s x := by
  have hp := tau_pos hn hs
  let G := fun y => if y ≤ time s z then (1:ℝ) else 0
  unfold head TF.headMass
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic]
  refine Eq.trans ?_ ((push hn hs G).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (interval_meas s)] with t ht
    simp only [indicator,G,mem_Iic,(time_strict s).le_iff_le ht hz]
    split <;> simp
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hh : center n s + tau n s*x ≤ time s z ↔ x ≤ std n s z := by
    rw [std,le_div_iff₀ hp];constructor <;> intro h <;> nlinarith
  simp only [indicator,G,mem_Iic,hh]
  split <;> simp

theorem cost_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hz : z ∈ interval s) :
    cost n s z / tau n s = height n s *
      ∫ x in Ioi (std n s z), (x-shift n s)*shape n s x := by
  have hp := tau_pos hn hs
  let G := fun y => if time s z < y then (y-mean0 n s)/tau n s else 0
  unfold cost TF.tailCost
  rw [← integral_indicator measurableSet_Ioi,← integral_div,← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ ((push hn hs G).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (interval_meas s)] with t ht
    simp only [indicator,G,mem_Ioi,(time_strict s).lt_iff_lt hz ht,mean0]
    split <;> ring
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have hh : time s z < center n s + tau n s*x ↔ std n s z < x := by
    rw [std,div_lt_iff₀ hp];constructor <;> intro h <;> nlinarith
  simp only [indicator,G,mem_Ioi,hh]
  split
  · unfold shift mean0
    field_simp
    ring_nf
    simp
  simp

theorem std_center (n : ℕ) (s : ℝ) : std n s (scale n s) = 0 := by
  simp [std,center]

end Planar.TS
