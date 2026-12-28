import PRMatched
import PRQuantile

/-! Equality in Brunn–Minkowski implies that the projected laws
of the two equal-volume bodies agree after aligning their left ends.
The proof first identifies the derivative of every interior quantile
and only uses continuity at the two endpoints. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}

theorem quant_shift (hk : Body K) (hl : Body L) (hs : IsCompact S)
    (vs : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hm : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ S)
    (hv : volume.real K = volume.real L) (hw : volume.real S ≤ volume.real K)
    (hc : c ∈ Icc 0 (volume.real K)) :
    quant K c - quant L c = left K - left L := by
  let G := fun t => quant K t - quant L t
  have hg : ContinuousOn G (Icc 0 (volume.real K)) :=
    hk.quant_cont.sub (by rw [hv]; exact hl.quant_cont)
  have hd (t : ℝ) (ht : t ∈ interior (Icc 0 (volume.real K))) : HasDerivAt G 0 t := by
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo 0 (volume.real L) := by rwa [← hv]
    have heq := matched hk hl hs vs ha hb he hm hv hw
      (hk.quant_inner ht) (hl.quant_inner ht') ht.1 ht.2
      (hk.quant_spec (Ioo_subset_Icc_self ht)).2 (hl.quant_spec (Ioo_subset_Icc_self ht')).2
    have hh := (hk.quant_deriv ht).sub (hl.quant_deriv ht')
    rw [heq,sub_self] at hh
    exact hh
  have hf : DifferentiableOn ℝ G (interior (Icc 0 (volume.real K))) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hp := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg hf (fun t ht => (hd t ht).deriv.ge)
  have hq := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg hf (fun t ht => (hd t ht).deriv.le)
  have h0 := left_mem_Icc.mpr hk.pos.le
  have h : G c = G 0 := le_antisymm (hq h0 hc hc.1) (hp h0 hc hc.1)
  simpa only [G,hk.quant_zero,hl.quant_zero] using h

theorem cum_le_of_shift (hk : Body K) (hl : Body L) (hv : volume.real K = volume.real L)
    (hh : ∀ c ∈ Icc 0 (volume.real K), quant K c - quant L c = left K - left L)
    (t : ℝ) : cum K (t+left K) ≤ cum L (t+left L) := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hlt
  have hc : c ∈ Icc 0 (volume.real K) :=
    ⟨measureReal_nonneg.trans hc₁.le,hc₂.le.trans (measureReal_mono
      (s₁:=below K (t+left K)) inter_subset_left hk.compact.measure_lt_top.ne)⟩
  have hc' : c ∈ Icc 0 (volume.real L) := by rwa [← hv]
  have hk' : quant K c < t+left K := lt_of_not_ge fun hn =>
    not_le.mpr hc₂ ((hk.cum_mono hn).trans_eq (hk.quant_spec hc).2)
  have hl' : t+left L < quant L c := lt_of_not_ge fun hn =>
    not_le.mpr hc₁ ((hl.quant_spec hc').2.symm.trans_le (hl.cum_mono hn))
  linarith only [hh c hc,hk',hl']

theorem cut_rigidity (n : ℕ) : Rigidity n := by
  intro K L S hK hL hs vK vL vs hp a b ha hb he hm hv hw t
  have hk : Body K := ⟨hK,vK,hp⟩
  have hl : Body L := ⟨hL,vL,hp.trans_eq hv⟩
  have hh := fun (c : ℝ) (hc : c ∈ Icc 0 (volume.real K)) =>
    quant_shift hk hl hs vs ha hb he hm hv hw hc
  refine le_antisymm (cum_le_of_shift hk hl hv hh t)
    (cum_le_of_shift hl hk hv.symm ?_ t)
  intro c hc
  rw [← hv] at hc
  linarith only [hh c hc]

end Planar.PR