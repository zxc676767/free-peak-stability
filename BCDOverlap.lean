import BATCharge

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCD
open Dimension HG BAP
variable {n : ℕ} {c : ℝ} {ι : Type*} [Fintype ι]
  {V : ι → Set (Space (n+1))} {U W : Set (Space (n+1))}

/-- Only puncture the charged sets, so the original windows remain compact
and may still be contracted about the marked point. -/
theorem disjoint_sum (hu : IsCompact U) (hw : IsCompact W)
    (ha : ∀ i, IsCompact (V i))
    (hdis : ∀ i j, i≠j → ∀ x∈V i, x∈V j → x=0) :
    ∑ i, volume.real ((V i∩U) \ (V i∩W)) ≤ volume.real (U \ W) := by
  let L := fun i => ((V i∩U) \ (V i∩W)) \ {0}
  have he (i) : volume.real ((V i∩U) \ (V i∩W)) = volume.real (L i) := by
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x : Space (n+1), x≠0 by simp [ae_iff]] with x hx
    exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  have hs (i) : L i ⊆ U \ W :=
    fun _ hx => ⟨hx.1.1.2,fun h => hx.1.2 ⟨hx.1.1.1,h⟩⟩
  have hd : Pairwise (Disjoint on L) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hx.2 (hdis i j hij x hx.1.1.1 hy.1.1.1)
  have hm (i) : MeasurableSet (L i) :=
    (((ha i).inter hu).measurableSet.diff ((ha i).inter hw).measurableSet).diff
      (measurableSet_singleton _)
  have ht : volume (U \ W)≠∞ :=
    measure_ne_top_of_subset (show U \ W ⊆ U from diff_subset) hu.measure_lt_top.ne
  simp_rw [he]
  rw [←measureReal_iUnion_fintype hd hm (fun i => measure_ne_top_of_subset (hs i) ht)]
  exact measureReal_mono (iUnion_subset hs) ht

theorem assembly (hu : IsCompact U) (hw : IsCompact W) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : ∀ i, IsCompact (V i))
    (hdis : ∀ i j, i≠j → ∀ x∈V i, x∈V j → x=0) :
    ∑ i, tested (V i) U W c ≤ delta U W+c*(volume.real U-volume.real W) := by
  have he (i) : tested (V i) U W c =
      (1+c)*volume.real ((V i∩U) \ (V i∩W)) + (1-c)*volume.real ((V i∩W) \ (V i∩U)) :=
    BAT.signed ((ha i).inter hu) ((ha i).inter hw) c
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,BAT.signed hu hw]
  exact add_le_add (mul_le_mul_of_nonneg_left (disjoint_sum hu hw ha hdis) (by linarith only [hc.1]))
    (mul_le_mul_of_nonneg_left (disjoint_sum hw hu ha hdis) (sub_nonneg.mpr hc.2.le))

end Planar.BCD

