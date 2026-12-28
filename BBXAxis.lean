import BBXWeights
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}

def unitPair (n : ℕ) (s ε c β : ℝ) (x : Space n) (i : Fin n) :=
  let p := mark n ε
  ordinary n s c (1-axis i x-β*(1-axis i p)) +
    ordinary n s c (1-(-axis i) x-β*(1-(-axis i) p))

theorem unit_abs (h₁ : l≤price n s (-c)) (h₂ : l≤price n s c) (r : ℝ) :
    l*|r| ≤ ordinary n s c r := by
  rcases le_total r 0 with h | h
  · simp only [ordinary,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_mul,zero_add,
      abs_of_nonpos h,mul_comm l]
    exact mul_le_mul_of_nonneg_left h₂ (neg_nonneg.mpr h)
  simp only [ordinary,max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,add_zero,
    abs_of_nonneg h,mul_comm l]
  exact mul_le_mul_of_nonneg_left h₁ h

theorem axis_control (hn : 1<n) (hl : 0<l) (h₁ : l≤price n s (-c)) (h₂ : l≤price n s c)
    (ε β : ℝ) (x : Space n) :
    l*dist n ε β x ≤ ∑ i, unitPair n s ε c β x i := by
  refine (mul_le_mul_of_nonneg_left (IP.axes hn (β-1) (change n ε β x)) hl.le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he₁ : 1-axis i x-β*(1-axis i (mark n ε)) = -(β-1+change n ε β x i) := by
    rw [change,axis_apply,axis_apply];ring
  have he₂ : 1-(-axis i) x-β*(1-(-axis i) (mark n ε)) = -(β-1-change n ε β x i) := by
    simp only [change,ContinuousLinearMap.neg_apply,axis_apply];ring
  dsimp only [unitPair]
  rw [he₁,he₂,mul_add]
  exact add_le_add (by simpa only [abs_neg] using unit_abs h₁ h₂ (-(β-1+change n ε β x i))) (by simpa only [abs_neg] using unit_abs h₁ h₂ (-(β-1-change n ε β x i)))

theorem unit_zero (n : ℕ) (s ε c : ℝ) : (∑ i, unitPair n s ε c 1 (mark n ε) i) = 0 := by
  simp [unitPair,ordinary]
end Planar.BBX
