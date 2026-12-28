import BEACertificate
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEA
open Dimension NP NJ OP
variable {m : ℕ} {s c ε M τ : ℝ} {K A B X : Set (Space (m+2))} {p : Space (m+2)}
    {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}


theorem Built.center (h : Built s c K A B X p ε M τ) (x : Space (m+2)) :
    Built s c K A B (NJ.center X x) p ε M τ := by
  obtain ⟨hx,ι,hι,l,μ,α,w,hf,hg,ha,hb,he,hl⟩ := h
  rw [NJ.center_eq]
  exact ⟨hx.translate (-x),ι,hι,l,μ,α,_,hf,BEG.translate hg x,ha,hb,he,hl⟩

theorem Built.translate (h : Built s c K A B X p ε M τ) (x : Space (m+2)) :
    Built s c K A B ((fun y => x+y) '' X) p ε M τ := by
  simpa only [NJ.center_eq,neg_neg] using h.center (-x)

theorem Built.bounds (h : Built s c K A B X p ε M τ) (hk : PR.Solid K)
    (hv : volume.real K=1) (ht : 0≤τ) (hm : 0≤M) (hs : τ*M≤1/2) :
    BEH.Bounds ((m+2:ℕ):ℝ) (τ*M) (volume.real X) (BEM.lin K X/((m+2:ℕ):ℝ)) := by
  obtain ⟨x,hz⟩ := h.1.interior_nonempty
  obtain ⟨hx,ι,hι,l,μ,α,w,hf,hg,ha,hb,_⟩ := h.center x
  have he : BEM.lin K (NJ.center X x)=BEM.lin K X := by
    rw [BEM.facets hk hf hx,BEM.facets hk hf h.1]
    simp only [OP.center_sup h.1,mul_sub,Finset.sum_sub_distrib,BEG.balance hk hf,sub_zero]
  have hb' := BEH.estimate hk hv hf hx (interior_subset (NJ.center_zero hz)) hg ha hb ht hm hs
  rwa [he,NJ.center_eq,PR.vol_translate] at hb'

theorem Built.reverse (h : Built s c K A B X p ε M τ) (hk : PR.Solid K)
    (hv : volume.real K=1) : BEM.lin X K=((m+2:ℕ):ℝ) := by
  obtain ⟨hx,ι,hι,l,μ,α,w,hf,hg,_,hb,_⟩ := h
  exact BEH.reverse hk hv hf hx hg hb

private theorem change (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    {Y : Set (Space (m+2))} (hy : PR.Solid Y) :
    BEM.lin K Y-BEM.lin X Y=τ*(∑ i,μ i*α i*supVal Y (l i)) := by
  rw [BEM.facets hk hf hy,BEM.facets hx hg hy,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Built.price (h : Built s c K A B X p ε M τ) (hk : PR.Solid K)
    (ha : PR.Solid A) (hb : PR.Solid B) :
    (BEM.lin K B-BEM.lin X B)-(BEM.lin K A-BEM.lin X A)=
      τ*BEO.value s c K (BEO.speed K A B) (BDN.artificial K p ε) := by
  obtain ⟨hx,ι,hι,l,μ,α,w,hf,hg,_,_,he,_⟩ := h
  rw [change hk hf hx hg hb,change hk hf hx hg ha,←he]
  simp only [mul_sub,Finset.sum_sub_distrib]

theorem Built.test (h : Built s c K A B X p ε M τ) (hk : PR.Solid K) (ht : 0≤τ)
    {Y : Set (Space (m+2))} (hy : PR.Solid Y) :
    BEM.lin K Y-BEM.lin X Y ≤
      τ*BEO.value s c K (BEO.field K Y) (BDN.artificial K p ε) := by
  obtain ⟨hx,ι,hι,l,μ,α,w,hf,hg,_,_,_,hl⟩ := h
  rw [change hk hf hx hg hy]
  exact mul_le_mul_of_nonneg_left (hl Y) ht

theorem Built.charge (h : Built s c K A B X p ε M τ) (hk : PR.Solid K) (ht : 0≤τ) :
    ((m+2:ℕ):ℝ)*(BEM.lin K X/((m+2:ℕ):ℝ)-volume.real X) ≤
      τ*BEO.value s c K (BEO.field K X) (BDN.artificial K p ε) := by
  obtain ⟨hx,ι,hι,l,μ,α,w,hf,hg,_,_,_,hl⟩ := h
  rw [←BEH.charge hk hf hx hg]
  exact mul_le_mul_of_nonneg_left (hl X) ht

end Planar.BEA
