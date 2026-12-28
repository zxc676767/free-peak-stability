import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import BDIResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDR
variable {ι : Type} [Fintype ι] {m a u f r : ι → ℝ} {b q x k L t M : ℝ}

theorem fraction (hq : q∈Icc (0:ℝ) 1) (hx : 0<1-x) :
    1-q*x-x^2 ≤ (1-x)^q := by
  have h := Real.log_le_sub_one_of_pos hx
  have hh := mul_le_mul_of_nonpos_left h (sub_nonpos.mpr hq.2)
  have he := hh.trans (show (q-1)*Real.log (1-x) ≤ Real.exp ((q-1)*Real.log (1-x))-1
    by linarith only [Real.add_one_le_exp ((q-1)*Real.log (1-x))])
  rw [mul_comm (q-1) (Real.log _),←Real.rpow_def_of_pos hx] at he
  have hu := mul_le_mul_of_nonneg_left he hx.le
  have hr : (1-x)*(1-x)^(q-1)=(1-x)^q := by
    nth_rw 1 [←Real.rpow_one (1-x)]
    rw [←Real.rpow_add hx,add_sub_cancel]
  linarith only [hu,hr,mul_nonneg hq.1 (sq_nonneg x)]

theorem centered (hm : ∀ i, 0≤m i) (hk : ∀ i, |f i|≤k)
    (hL : 0≤L) (hr : ∀ i, r i ≤ L*m i) (hz : ∑ i,r i=0) :
    |∑ i,f i*r i| ≤ 2*k*L*(∑ i,m i) := by
  have sub (g : ι → ℝ) (hg : ∀ i, |g i|≤k) :
      ∑ i,g i*r i ≤ 2*k*L*(∑ i,m i) := by
    calc
      _ = ∑ i,(g i+k)*r i := by simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,hz]; ring
      _ ≤ ∑ i,(g i+k)*(L*m i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i)
          (by linarith only [(abs_le.mp (hg i)).1])
      _ ≤ ∑ i, 2*k*(L*m i) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (by linarith only [(abs_le.mp (hg i)).2]) (mul_nonneg hL (hm i))
      _ = _ := by rw [←Finset.mul_sum,←Finset.mul_sum]; ring
  refine abs_le.mpr ⟨?_,sub f hk⟩
  have h := sub (fun i => -f i) (by simpa using hk)
  simp only [neg_mul, Finset.sum_neg_distrib] at h
  linarith only [h]

end Planar.BDR
