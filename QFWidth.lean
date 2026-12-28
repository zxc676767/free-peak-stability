import QFCentered

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.QF
open BP HD
variable {n : ℕ} {a b β M : ℝ}


def dropMean (n : ℕ) (a : ℝ) := (n:ℝ) - avg n (BP.low 0 a)
def width (n : ℕ) (a : ℝ) := a - avg n (BP.low 0 a)

theorem width_nonneg (hn : 0 < n) (ha : 0 < a) : 0 ≤ width n a := by
  rw [width,← L_one hn ha]; exact L_nonneg n 1 ha

theorem dropMean_eq (hn : 0 < n) (ha : 0 < a) :
    dropMean n a = w n a / HD.G (n-1) a := by
  have hf : ((n-1).factorial:ℝ) ≠ 0 := by positivity
  rw [dropMean,(low_formula hn ha).1,deficit,HD.F,mul_div_cancel₀ _ hf,w,mul_comm (Real.exp _)]

theorem dropMean_pos (hn : 0 < n) (ha : 0 < a) : 0 < dropMean n a := by
  rw [dropMean_eq hn ha]
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos ha _)) (G_pos _ ha)

theorem width_eq (n : ℕ) (a : ℝ) : width n a = a - (n:ℝ) + dropMean n a := by
  unfold width dropMean;ring

theorem variance_eq (hn : 0 < n) (ha : 0 < a) :
    BP.var n (BP.low 0 a) = (n:ℝ) - (1+width n a) * dropMean n a := by
  rw [(low_formula hn ha).2,width,dropMean]
  ring

theorem width_bound (hn : 0 < n) (ha : 0 < a) : width n a * dropMean n a ≤ (n:ℝ) := by
  have h := low_nonneg hn ha
  rw [variance_eq hn ha] at h
  linarith only [h,dropMean_pos hn ha]

theorem fourth_bound (hn : 0 < n) (h : (n:ℝ) ≤ a) :
    (a-(n:ℝ))^3 * dropMean n a ≤ 3*((n:ℝ)^2+2*n) := by
  have hp : 0 < (n:ℝ) := by positivity
  have ha := hp.trans_le h
  have hw : 0 ≤ w n a := mul_nonneg (Real.exp_pos _).le (pow_nonneg ha.le _)
  have e2 : Q n 2 a ≤ n*HD.G (n-1) a := by
    rw [Q_succ hn ha.le 0,Q_one hn ha.le,Q_zero]
    norm_num
    linarith only [hw,mul_nonneg hw (sub_nonneg.mpr h)]
  have e3 : Q n 3 a ≤ 2*n*HD.G (n-1) a := by
    rw [Q_succ hn ha.le 1,Q_one hn ha.le]
    norm_num
    linarith only [e2,mul_nonneg hp.le hw,mul_nonneg hw (sq_nonneg (a-(n:ℝ)))]
  have e4 := Q_four n a
  rw [Q_succ hn ha.le 2] at e4
  norm_num at e4
  rw [dropMean_eq hn ha,← mul_div_assoc,div_le_iff₀ (G_pos _ ha)]
  linarith only [e4,e3,mul_le_mul_of_nonneg_left e2 hp.le]

end Planar.QF
