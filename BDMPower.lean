import BDDBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDM
open Dimension HG
variable {n : ℕ} {u v w A B C d β r : ℝ} {K P Q U : Set (Space n)}
  {x a : Space n} {W : ℝ → Set (Space n)}

theorem powers (hv : 0≤v) (hw : 0≤w) (hr : 1≤r) (hv' : v≤r) (hw' : w≤r)
    (hB : 0≤B) (hh : v-w≤B) (n : ℕ) :
    v^n-w^n ≤ n*B*r^n := by
  have hr' := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (v^n-w^n)*v+w^n*(v-w) := by rw [pow_succ,pow_succ]; ring
      _ ≤ n*B*r^n*r+r^n*B*r := by
        apply add_le_add
        · exact mul_le_mul ih hv' hv (by positivity)
        exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hw _)).trans
          ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hw' n) hB).trans
            (le_mul_of_one_le_right (by positivity) hr))
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

theorem compact_shell (hk : PR.Solid K) (x : Space n) (r : ℝ) :
    IsCompact (BDD.shell K x r) := by
  by_cases h : 0<r
  · rw [BDD.shell_pos _ _ h]
    exact BL.shell_compact hk _ _
  rw [BDD.shell_nonpos _ _ (not_lt.mp h)]
  exact isCompact_empty

theorem volume_shell (hn : 0<n) (K : Set (Space n)) (x : Space n) (r : ℝ) :
    volume.real (BDD.shell K x r) = max r 0^n*volume.real K := by
  by_cases h : 0<r
  · rw [BDD.shell_pos _ _ h,max_eq_left h.le,BL.shell_vol _ _ h.le]
  rw [BDD.shell_nonpos _ _ (not_lt.mp h),max_eq_right (not_lt.mp h),
    measureReal_empty,zero_pow hn.ne',zero_mul]

theorem compare_shell (hw : delta K U ≤ C*d) (hd : 0<d) (hu : 0<u)
    (hr : r≤u+1) (x : Space n) :
    delta (BDD.shell K x r) (BDD.shell U x r) ≤ |C| * d*(u+1)^n := by
  by_cases h : 0<r
  · rw [BDD.shell_pos _ _ h,BDD.shell_pos _ _ h,delta_shell K U x h,mul_comm (|C| * d)]
    exact mul_le_mul (pow_le_pow_left₀ h.le hr n)
      (hw.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd.le)) (delta_nn K U) (by positivity)
  rw [BDD.shell_nonpos _ _ (not_lt.mp h),BDD.shell_nonpos _ _ (not_lt.mp h),
    delta_empty,measureReal_empty]
  positivity

end Planar.BDM
