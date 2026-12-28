import BBKValues

noncomputable section
namespace Planar.BBK

/-- Rational witnesses for the three quantile comparisons and the two prices. -/
theorem bounds :
    A (29/10) < B (29/14) ∧
    B 2 < A 3 ∧
    6 - A (29/10) < A (23/5) ∧
    A 3 < 3 ∧
    108/1000 < p (29/10) ∧
    108/1000 < p (23/5) ∧
    p 3 < 181/1000 ∧
    108/1000 < q (29/14) ∧
    q 2 < 181/1000 := by
  unfold A B p q
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [x29.1,x14.2]
  · linarith only [two.1,x3.2]
  · linarith only [x29.2,x23.2]
  · linarith only [x3.1]
  · linarith only [x29.1]
  · linarith only [x23.1]
  · linarith only [x3.2]
  · linarith only [x14.1]
  · linarith only [two.2]

end Planar.BBK

