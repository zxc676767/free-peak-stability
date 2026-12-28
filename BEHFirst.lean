import BEMEnergy
import BEGResult
import BEMFacet
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEH
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K X : Set (Space (m+2))} {M τ : ℝ}

theorem root_pow {n : ℕ} (hn : 0<n) {x : ℝ} (hx : 0≤x) :
    (x^(1/(n:ℝ)))^n=x := by
  rw [←Real.rpow_mul_natCast hx,one_div_mul_cancel (show (n:ℝ)≠0 by positivity),Real.rpow_one]

/-- Minkowski's first inequality in the unnormalized first-variation convention. -/
theorem first (hk : PR.Solid K) (hx : PR.Solid X) :
    (volume.real K^(1/((m+2:ℕ):ℝ)))^(m+1)*volume.real X^(1/((m+2:ℕ):ℝ)) ≤
      BEM.lin K X/((m+2:ℕ):ℝ) := by
  let u := volume.real K^(1/((m+2:ℕ):ℝ))
  let v := volume.real X^(1/((m+2:ℕ):ℝ))
  have hu : 0<u := Real.rpow_pos_of_pos hk.pos _
  have hv : 0<v := Real.rpow_pos_of_pos hx.pos _
  have hpow : u^(m+2)=volume.real K := root_pow (by omega : 0<m+2) hk.pos.le
  rw [le_div_iff₀ (by positivity : 0<((m+2:ℕ):ℝ))]
  apply ge_of_tendsto (BEM.first hk hx)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  have h := BEF.bm (by omega : 0<m+2) hk hx ht'.le
  have h' := pow_le_pow_left₀ (show 0≤u+t*v by positivity) h (m+2)
  rw [root_pow (by omega : 0<m+2) measureReal_nonneg] at h'
  have hw := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (show (-2:ℝ)≤t*v/u by
      exact (show (-2:ℝ)≤0 by norm_num).trans (by positivity)) (m+2)) (pow_pos hu (m+2)).le
  rw [←mul_pow,show (1+t*v/u)*u=u+t*v by rw [add_mul,one_mul,div_mul_cancel₀ _ hu.ne']] at hw
  have hh := hw.trans h'
  rw [add_mul,one_mul] at hh
  change u^(m+1)*v*((m+2:ℕ):ℝ) ≤ (volume.real (K+t • X)-volume.real K)/t
  rw [le_div_iff₀ ht']
  have he : ((m+2:ℕ):ℝ)*(t*v/u)*u^(m+2)=u^(m+1)*v*((m+2:ℕ):ℝ)*t := by
    rw [pow_succ];field_simp;ring
  rw [he,hpow] at hh
  linarith only [hh]

end Planar.BEH
