import BBKCert

noncomputable section
namespace Planar.BBK

set_option maxHeartbeats 600000 in
theorem x29 : 5502/100000 < Real.exp (-(29/10)) ∧ Real.exp (-(29/10)) < 5503/100000 := by
  apply bracket (x:=29/10) <;> norm_num [abs_div,abs_neg,poly,remainder,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 600000 in
theorem x14 : 12600/100000 < Real.exp (-(29/14)) ∧ Real.exp (-(29/14)) < 12601/100000 := by
  apply bracket (x:=29/14) <;> norm_num [abs_div,abs_neg,poly,remainder,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 600000 in
theorem x3 : 4978/100000 < Real.exp (-(3)) ∧ Real.exp (-(3)) < 4979/100000 := by
  apply bracket (x:=3) <;> norm_num [abs_div,abs_neg,poly,remainder,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 600000 in
theorem x23 : 1005/100000 < Real.exp (-(23/5)) ∧ Real.exp (-(23/5)) < 1006/100000 := by
  apply bracket (x:=23/5) <;> norm_num [abs_div,abs_neg,poly,remainder,Finset.sum_range_succ,Nat.factorial]

end Planar.BBK

