import BEHResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEH
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K X : Set (Space (m+2))} {M τ : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}

theorem power_lower (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) (hx : PR.Solid X) (hz : 0∈X)
    (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (ha : ∀ i, |α i|≤M) (ht : 0≤τ) (hs : τ*M≤1) :
    (1-τ*M)^(((m+2:ℕ):ℝ)/((m+1:ℕ):ℝ))≤volume.real X := by
  let u := volume.real X^(1/((m+2:ℕ):ℝ))
  have hu : 0<u := Real.rpow_pos_of_pos hx.pos _
  have hb : u^(m+2)=volume.real X := root_pow (by omega : 0<m+2) hx.pos.le
  have hl := first hk hx
  rw [hv,Real.one_rpow,one_pow,one_mul] at hl
  have hw : 1-τ*M≤u^(m+1) := by
    apply le_of_mul_le_mul_right _ hu
    rw [←pow_succ,hb]
    exact (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs)).trans (lower hk hf hx hz hg ha ht)
  refine (Real.rpow_le_rpow (sub_nonneg.mpr hs) hw
    (show 0≤((m+2:ℕ):ℝ)/((m+1:ℕ):ℝ) by positivity)).trans_eq ?_
  rw [←Real.rpow_natCast_mul hu.le,mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ)≠0),
    Real.rpow_natCast,hb]

theorem ratio (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) (hx : PR.Solid X) (hz : 0∈X)
    (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (ha : ∀ i, |α i|≤M) (hb : ∑ i, μ i*α i=0)
    (ht : 0≤τ) (hm : 0≤M) (hs : τ*M≤1/2) :
    BEM.lin K X/((m+2:ℕ):ℝ)≤volume.real X/(1-τ*M) ∧
      volume.real X/(1-τ*M)≤2 := by
  have hu := lower hk hf hx hz hg ha ht
  have hp : 0<1-τ*M := by linarith only [hs]
  exact ⟨(le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hu),
    (div_le_iff₀ hp).mpr (by
      linarith only [hs,(estimate hk hv hf hx hz hg ha hb ht hm hs).upper])⟩

end Planar.BEH
