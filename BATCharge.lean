import BAPModel
import YMCharge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BAT
open Dimension ND Ref HG BAP
variable {n : ℕ} {s c d y t : ℝ} {ι : Type*} [Fintype ι]
  {A : ι → Set (Space n)} {U W : Set (Space n)}

theorem part (hu : IsCompact U) (hw : IsCompact W)
    (ha : ∀ i, IsCompact (A i)) (hn : Pairwise (Disjoint on A)) :
    ∑ i, volume.real ((A i∩U) \ (A i∩W)) ≤ volume.real (U \ W) := by
  let L := fun i => (A i∩U) \ (A i∩W)
  have hs (i) : L i ⊆ U \ W :=
    fun _ hx => ⟨hx.1.2,fun h => hx.2 ⟨hx.1.1,h⟩⟩
  have hd : Pairwise (Disjoint on L) := by
    intro i j hij
    exact (hn hij).mono (diff_subset.trans inter_subset_left) (diff_subset.trans inter_subset_left)
  have hm (i) : MeasurableSet (L i) :=
    ((ha i).inter hu).measurableSet.diff ((ha i).inter hw).measurableSet
  have he : volume (U \ W)≠∞ := measure_ne_top_of_subset (show U \ W ⊆ U from diff_subset) hu.measure_lt_top.ne
  rw [←measureReal_iUnion_fintype hd hm (fun i => measure_ne_top_of_subset (hs i) he)]
  exact measureReal_mono (iUnion_subset hs) he

theorem signed (hu : IsCompact U) (hw : IsCompact W) (c : ℝ) :
    delta U W + c*(volume.real U-volume.real W) =
      (1+c)*volume.real (U \ W) + (1-c)*volume.real (W \ U) := by
  have h₁ := measureReal_inter_add_diff (μ:=volume) hw.measurableSet hu.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff (μ:=volume) hu.measurableSet hw.measure_lt_top.ne
  rw [inter_comm] at h₂
  rw [←h₁,←h₂,HG.delta]
  ring

theorem assembly (hu : IsCompact U) (hw : IsCompact W) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : ∀ i, IsCompact (A i)) (hn : Pairwise (Disjoint on A)) :
    ∑ i, tested (A i) U W c ≤ delta U W+c*(volume.real U-volume.real W) := by
  have he (i) : tested (A i) U W c =
      (1+c)*volume.real ((A i∩U) \ (A i∩W)) + (1-c)*volume.real ((A i∩W) \ (A i∩U)) :=
    signed ((ha i).inter hu) ((ha i).inter hw) c
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,signed hu hw]
  exact add_le_add (mul_le_mul_of_nonneg_left (part hu hw ha hn) (by linarith only [hc.1]))
    (mul_le_mul_of_nonneg_left (part hw hu ha hn) (sub_nonneg.mpr hc.2.le))

end Planar.BAT
