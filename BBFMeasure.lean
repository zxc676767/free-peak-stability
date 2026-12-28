import BBFBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}

def tip (n : ℕ) (ε : ℝ) := box n ∩ {x | BAV.width n ε < total n x}

def faceCut (n : ℕ) (ε : ℝ) := box n ∩ {x | BAV.width n ε ≤ total n x}

def faceAxis (n : ℕ) (ε : ℝ) := box n ∩ {x | total n x ≤ BAV.width n ε}

theorem tip_measure (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) :
    volume.real (tip n ε)=ε^n/(n.factorial:ℝ) := by
  have he : tip n ε = -(cap n ε) := by
    ext x
    change x∈box n ∧ BAV.width n ε < total n x ↔ -x∈box n ∧ total n (-x)< -BAV.width n ε
    rw [map_neg,neg_lt_neg_iff]
    exact and_congr ⟨box_neg,fun h => by simpa using box_neg h⟩ Iff.rfl
  rw [he,←cap_volume n hε]
  simp [Measure.real]

theorem axis_area (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) :
    volume.real (faceAxis n ε) = 2^n-ε^n/(n.factorial:ℝ) := by
  have hb : IsCompact (box n) := HB.rect_compact _ _
  have h₀ : volume.real (box n)=2^n := by
    rw [box,HB.rect_vol (fun _ => (show (-1:ℝ)≤1 by norm_num))]
    simp [show (1:ℝ)-(-1)=2 by norm_num]
  have hm : MeasurableSet (tip n ε) :=
    hb.measurableSet.inter (isOpen_lt continuous_const (total n).continuous).measurableSet
  have hh : faceAxis n ε=box n \ tip n ε := by
    ext x
    simp only [faceAxis,tip,mem_inter_iff,mem_diff,mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1,fun f => not_lt_of_ge h.2 f.2⟩
    exact fun h => ⟨h.1,le_of_not_gt fun f => h.2 ⟨h.1,f⟩⟩
  rw [hh,measureReal_diff (show tip n ε ⊆ box n from inter_subset_left) hm hb.measure_lt_top.ne,h₀,tip_measure n hε]

theorem diagonal_area (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) :
    volume.real (faceCut n ε) = ε^n/(n.factorial:ℝ) := by
  have hb : IsCompact (box n) := HB.rect_compact _ _
  have hf : volume (faceCut n ε) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hb.measure_lt_top.ne
  refine le_antisymm ?_ ((tip_measure n hε).symm.trans_le
    (measureReal_mono (show tip n ε ⊆ faceCut n ε from fun x h => ⟨h.1,(show BAV.width n ε < total n x from h.2).le⟩) hf))
  have ht : Tendsto (fun η : ℝ => η^n/(n.factorial:ℝ)) (𝓝[>] ε) (𝓝 (ε^n/(n.factorial:ℝ))) :=
    ((continuous_id.pow n).div_const _).continuousWithinAt
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ η in 𝓝[>] ε, η < 1 from nhdsWithin_le_nhds (gt_mem_nhds hε.2))] with η hh hu
  have hl : ε<η := hh
  have he : faceCut n ε ⊆ tip n η :=
    fun _ h => ⟨h.1,(sub_lt_sub_left hl (n:ℝ)).trans_le h.2⟩
  rw [←tip_measure n (show η∈Ioo (0:ℝ) 1 from ⟨hε.1.trans hl,hu⟩)]
  exact measureReal_mono he (measure_ne_top_of_subset inter_subset_left hb.measure_lt_top.ne)

end Planar.BBF
