import BDYResult

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BDY
open Dimension NP BCL YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h k g m a : ι → ℝ} {x : Space (n+1)}

variable {p : Space (n+1)}

/-- If the price mask is the true offset from a marked point, changing
the center of dilation has no effect on the admissible certificates. -/
theorem certificate_center (he : ∀ i, k i=h i-l i p) :
    Certificate s l h k m c a ↔ BCL.Certificate s l k m c a := by
  have hh (hv : ∀ x, ∑ i, m i*a i*l i x=0) :
      ∑ i, m i*a i*k i = ∑ i, m i*a i*h i := by
    simp only [he,mul_sub,Finset.sum_sub_distrib,hv,sub_zero]
  exact ⟨fun ha => ⟨ha.1,ha.2.1,(hh ha.2.1).trans ha.2.2⟩,
    fun ha => ⟨ha.1,ha.2.1,(hh ha.2.1).symm.trans ha.2.2⟩⟩

theorem center (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (he : ∀ i, k i=h i-l i p) (g : ι → ℝ) :
    value s l h k g m c = ⨅ β, ⨅ x, bill s l k g m c β x := by
  obtain ⟨u,hu,hu'⟩ := dual (l:=l) (h:=h) hn hs hc hm k g
  obtain ⟨v,hv,hv'⟩ := BCL.dual (l:=l) (h:=k) hn hs hc hm g
  exact le_antisymm (hu'.symm.trans_le (BCL.bound_inf hm ((certificate_center he).mp hu) g))
    (hv'.symm.trans_le (bound_inf hm ((certificate_center he).mpr hv) g))

end Planar.BDY
