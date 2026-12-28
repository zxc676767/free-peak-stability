import HWExp

noncomputable section
open Set Real
namespace Planar.Warp
variable {x y z c t : ℝ}
set_option maxHeartbeats 1600000

theorem high (hx : 0 < x) (ht : tail3 x = 3*(1-61/1000)) :
    40746/100000 < mass3 x := by
  apply below3 hx ht (y := 381951/100000) <;>
    norm_num [upper,Finset.sum_range_succ,Nat.factorial]

theorem low (hy : 0 < y) (ht : tail3 y = 3*(1-(-61/1000))) :
    42971/100000 < mass3 y := by
  apply below3 hy ht (y := 352847/100000) <;>
    norm_num [upper,Finset.sum_range_succ,Nat.factorial]

theorem zero_face (hz : 0 < z) (ht : tail2 z = 1-(-61/1000)) :
    50742/100000 < mass2 z := by
  apply below2 hz ht (y := 255217/100000) <;>
    norm_num [upper,Finset.sum_range_succ,Nat.factorial]
end Planar.Warp
