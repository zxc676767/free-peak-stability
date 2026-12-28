import BBXDiag
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}


theorem linear_bound (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hS : 0<side n ε)
    (hl : 0<l) (h₁ : l≤price n s (-c)) (h₂ : l≤price n s c) (h₃ : l≤a)
    (h₄ : price n s c≤L) (h₅ : a≤L) (η β : ℝ) (x : Space n) :
    area n ε*(η-ε)*a+area n ε*(η-ε)*price n s c+
      margin n l L ε*dist n ε β x ≤ totalCost s ε η c β x a := by
  have ht := (hl.le.trans h₁)
  have hu := mul_nonneg (width_pos hn hε).le (dist_nn n ε β x)
  obtain ⟨hA,hB⟩ := diag hn hε η β x
  have ha := row_bound ht (hl.le.trans h₃) h₅ hA hu
  have hb := row_bound ht (hl.le.trans h₂) h₄ hB hu
  have hC := mul_le_mul_of_nonneg_left (add_le_add ha hb) (area_pos n hε.1).le
  have hD := mul_le_mul_of_nonneg_left (axis_control hn hl h₁ h₂ ε β x) hS.le
  unfold totalCost margin
  unfold row at hC
  unfold row ordinary
  linarith only [hC,hD]

theorem pair_unique (he : ε<η) (hm : 0<margin n l L ε)
    (hl : C = area n ε*(η-ε)*a+area n ε*(η-ε)*price n s c)
    (hd : ∀ (β : ℝ) (x : Space n),
      C+margin n l L ε*dist n ε β x ≤ totalCost s ε η c β x a)
    (β : ℝ) (x : Space n) :
    C ≤ totalCost s ε η c β x a ∧
      (totalCost s ε η c β x a = C ↔ β=1 ∧ x=mark n ε) := by
  have h := hd β x
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hm.le (dist_nn n ε β x))).trans h,?_⟩
  constructor
  · intro hc
    apply dist_eq.mp
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero];linarith only [h,hc]) hm)
      (dist_nn n ε β x)
  rintro ⟨rfl,rfl⟩
  exact (canonical he n s c a).trans hl.symm
end Planar.BBX
