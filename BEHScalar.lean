import BEFResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEH
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K X : Set (Space (m+2))} {M τ : ℝ}

structure Bounds (N e b z : ℝ) : Prop where
  upper : b≤1
  lower : 1-N*e≤b
  error : |z-1|≤2*e
  nonneg : 0≤z-b
  small : z-b≤2*e
  gap : 1-b≤2*N*(z-b)
  abs : |z-1|≤2*N*(z-b)

theorem scalar {u e b z : ℝ} (hu : 0<u) (he : 0≤e) (hs : e≤1/2)
    (hb : u^(m+2)=b) (hz : u≤z) (hk : u^(m+1)≤1) (hl : (1-e)*z≤b) :
    Bounds ((m+2:ℕ):ℝ) e b z := by
  have hu' : u≤1 := by
    by_contra! hh
    exact not_lt_of_ge hk (one_lt_pow₀ hh (by omega))
  have hbu : b≤u := by
    rw [←hb,pow_succ]
    simpa using mul_le_mul_of_nonneg_right hk hu.le
  have hw : 1-e≤u^(m+1) := by
    apply le_of_mul_le_mul_right _ hu
    rw [←pow_succ,hb]
    exact (mul_le_mul_of_nonneg_left hz (by linarith only [hs])).trans hl
  have hw' : 1-e≤u := by
    apply hw.trans
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu' (n:=m)) hu.le
  have hu₀ : 1/2≤u := by linarith only [hw',hs]
  have han : 0≤z-b := sub_nonneg.mpr (hbu.trans hz)
  have h₁ : 1-u≤2*(z-b) := by
    have h₀ : b≤u*u := by
      rw [←hb,pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu' (n:=m)) hu.le) hu.le
    nlinarith only [h₀,mul_nonneg (sub_nonneg.mpr hu₀) (sub_nonneg.mpr hu'),hz]
  have h₂ := one_add_mul_le_pow (show (-2:ℝ)≤u-1 by linarith only [hu]) (m+2)
  rw [show 1+(u-1)=u by ring,hb] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤((m+2:ℕ):ℝ))
  have hg : 1-b≤2*((m+2:ℕ):ℝ)*(z-b) := by linarith only [h₂,h₃]
  have hupp := hbu.trans hu'
  have hzz : z≤2 := by nlinarith only [mul_le_mul_of_nonneg_right hs (hu.le.trans hz),hl,hupp]
  have hsmall : z-b≤2*e := by nlinarith only [mul_le_mul_of_nonneg_left hzz he,hl]
  refine ⟨hupp,?_,?_,han,hsmall,hg,?_⟩
  · linarith only [h₂,mul_le_mul_of_nonneg_left hw' (by positivity : 0≤((m+2:ℕ):ℝ))]
  · exact abs_le.mpr ⟨by linarith only [he,hw',hz],by linarith only [hupp,hsmall]⟩
  refine abs_le.mpr ⟨by linarith only [han,hg],?_⟩
  have hN : 1≤2*((m+2:ℕ):ℝ) := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith only [hupp,mul_le_mul_of_nonneg_right hN han]

end Planar.BEH
