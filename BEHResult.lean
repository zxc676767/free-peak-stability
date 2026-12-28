import BEHGeometry
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEH
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K X : Set (Space (m+2))} {M τ : ℝ}

theorem limits {N : ℝ} {b z e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, Bounds N (e j) (b j) (z j)) :
    Tendsto b atTop (𝓝 1) ∧ Tendsto z atTop (𝓝 1) ∧
    Tendsto (fun j => z j-b j) atTop (𝓝 0) := by
  have hb : Tendsto b atTop (𝓝 1) := by
    have hh := (he.const_mul N).const_sub 1
    rw [mul_zero,sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
      (h.mono fun _ hj => hj.lower) (h.mono fun _ hj => hj.upper)
  have ha : Tendsto (fun j => z j-b j) atTop (𝓝 0) := by
    have hh := he.const_mul 2
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (h.mono fun _ hj => hj.nonneg) (h.mono fun _ hj => hj.small)
  exact ⟨hb,by simpa only [sub_add_cancel,zero_add] using ha.add hb,ha⟩

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}

theorem charge (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i)) :
    τ*(∑ i, μ i*α i*supVal X (l i)) =
      ((m+2:ℕ):ℝ)*(BEM.lin K X/((m+2:ℕ):ℝ)-volume.real X) := by
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : ((m+2:ℕ):ℝ)≠0),
    ←(BEM.basis hx hx).1,BEM.facets hk hf hx,BEM.facets hx hg hx,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem perturb (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ)
    (ha : ∀ i, |α i|≤M) (hb : ∑ i, μ i*α i=0)
    (hc : ∀ x, ∑ i, μ i*α i*l i x=0)
    (ht : 0≤τ) (hm : 0≤M) (hs : τ*M≤1/2) :
    ∃ X w, PR.Solid X ∧ 0∈interior X ∧
      BCW.Facets X l w (fun i => (1-τ*α i)*μ i) ∧
      Bounds ((m+2:ℕ):ℝ) (τ*M) (volume.real X) (BEM.lin K X/((m+2:ℕ):ℝ)) := by
  have hp (i) : 0<1-τ*α i := by
    linarith only [hs,mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha i)) ht]
  obtain ⟨X,w,hx,hz,hg⟩ := BEG.marked (by omega : 0<m+1) hk hf hp hc
  exact ⟨X,w,hx,hz,hg,estimate hk hv hf hx (interior_subset hz) hg ha hb ht hm hs⟩

end Planar.BEH
