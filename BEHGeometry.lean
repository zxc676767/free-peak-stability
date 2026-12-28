import BEHFirst
import BEHScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEH
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K X : Set (Space (m+2))} {M τ : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}

omit [Fintype ι] in
theorem read (hk : PR.Solid K) (hf : BCW.Facets K l w μ) (i : ι) :
    supVal K (l i)=w i := by
  obtain ⟨he,_,_,_,_,_,hq,hs,_⟩ := hf
  exact BCN.support hk he hq hs i

theorem sum (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) : ∑ i, μ i=((m+2:ℕ):ℝ) := by
  have he := (BEM.basis hk hk).1
  rw [hv,mul_one,BEM.facets hk hf hk] at he
  simpa only [read hk hf,mul_one] using he

theorem reverse (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) (hx : PR.Solid X)
    (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (hb : ∑ i, μ i*α i=0) : BEM.lin X K=((m+2:ℕ):ℝ) := by
  have he (i : ι) : (1-τ*α i)*μ i=μ i-τ*(μ i*α i) := by ring
  rw [BEM.facets hx hg hk]
  simp only [read hk hf,mul_one,he,Finset.sum_sub_distrib,←Finset.mul_sum,hb,mul_zero,
    sub_zero,sum hk hv hf]

theorem lower (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hz : 0∈X)
    (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (ha : ∀ i, |α i|≤M) (ht : 0≤τ) :
    (1-τ*M)*(BEM.lin K X/((m+2:ℕ):ℝ))≤volume.real X := by
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<((m+2:ℕ):ℝ)),mul_comm (volume.real X),
    ←(BEM.basis hx hx).1,BEM.facets hx hg hx,BEM.facets hk hf hx,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw := sup_mem hx hz (l i)
  rw [map_zero] at hw
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha i)) ht) 1)
    (BCW.weights hf i)) hw

theorem estimate (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) (hx : PR.Solid X) (hz : 0∈X)
    (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (ha : ∀ i, |α i|≤M) (hb : ∑ i, μ i*α i=0)
    (ht : 0≤τ) (hm : 0≤M) (hs : τ*M≤1/2) :
    Bounds ((m+2:ℕ):ℝ) (τ*M) (volume.real X) (BEM.lin K X/((m+2:ℕ):ℝ)) := by
  have hl := first hk hx
  have hr := first hx hk
  rw [hv,Real.one_rpow,one_pow,one_mul] at hl
  rw [hv,Real.one_rpow,mul_one,reverse hk hv hf hx hg hb,div_self (by positivity)] at hr
  exact scalar (Real.rpow_pos_of_pos hx.pos _) (mul_nonneg ht hm) hs
    (root_pow (by omega : 0<m+2) hx.pos.le) hl hr (lower hk hf hx hz hg ha ht)

end Planar.BEH
