import BDRResidual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDR
variable {ι : Type} [Fintype ι] {m a u f r : ι → ℝ} {b q x k L t M : ℝ}

theorem pairing (hq : q∈Icc (0:ℝ) 1) (hq' : 0<q) (ht : 0<t)
    (hm : ∀ i, 0≤m i) (ha : ∀ i, |a i|≤M) (hp : ∀ i, 0<1-t*a i)
    (hb : ∑ i,a i*m i=0) (hu : ∑ i,u i=b*(∑ i,m i))
    (hl : ∀ i, (1-t*a i)^q*m i ≤ u i) (hf : ∀ i, |f i|≤k) :
    |(∑ i,f i*(b*m i-u i))/(q*t) - ∑ i,f i*a i*m i| ≤
      2*k*(|b-1|+(t*M)^2)*(∑ i,m i)/(q*t) := by
  rw [div_sub' (mul_pos hq' ht).ne',abs_div,abs_of_pos (mul_pos hq' ht)]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hq' ht).le
  convert residual hq ht hm ha hp hb hu hl hf using 2
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Planar.BDR
