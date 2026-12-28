import BDRBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDR
variable {ι : Type} [Fintype ι] {m a u f r : ι → ℝ} {b q x k L t M : ℝ}

/-- Include new normals with zero old mass. All supports in this
normalization are evaluated at covectors of support one on the old body. -/
theorem residual (hq : q∈Icc (0:ℝ) 1) (ht : 0<t)
    (hm : ∀ i, 0≤m i) (ha : ∀ i, |a i|≤M) (hp : ∀ i, 0<1-t*a i)
    (hb : ∑ i,a i*m i=0) (hu : ∑ i,u i=b*(∑ i,m i))
    (hl : ∀ i, (1-t*a i)^q*m i ≤ u i) (hf : ∀ i, |f i|≤k) :
    |∑ i,f i*((b-q*t*a i)*m i-u i)| ≤
      2*k*(|b-1|+(t*M)^2)*(∑ i,m i) := by
  refine centered hm hf (by positivity) ?_ ?_
  · intro i
    have h₁ := fraction hq (hp i)
    have h₂ := mul_le_mul_of_nonneg_left (ha i) ht.le
    have h₃ := sq_le_sq.mpr (show |t*a i|≤|t*M| by
      rw [abs_mul,abs_of_pos ht]; exact h₂.trans (le_abs_self _))
    have h₄ : b-q*t*a i - (1-t*a i)^q ≤ |b-1|+(t*M)^2 := by
      linarith only [h₁,h₃,le_abs_self (b-1)]
    have hh := mul_le_mul_of_nonneg_right h₄ (hm i)
    rw [sub_mul] at hh
    exact (sub_le_sub_left (hl i) _).trans hh
  · simp_rw [sub_mul,mul_assoc (q*t) (a _) _,Finset.sum_sub_distrib,
      ←Finset.mul_sum,hb,hu]
    ring

end Planar.BDR
