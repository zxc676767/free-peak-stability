import OPCouple
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Y : Space n → Space n} {S : Set (Space n)} {t : ℝ}

def flow (Y : Space n → Space n) (t : ℝ) (x : Space n) := line x (Y x) t
theorem flow_eq (Y : Space n → Space n) (t : ℝ) (x : Space n) :
    flow Y t x = (1-t) • x + t • Y x := by
  simp only [flow,line,sub_smul,one_smul,smul_sub]
  abel

theorem flow_meas (h : Measurable Y) (t : ℝ) : Measurable (flow Y t) :=
  measurable_id.add (measurable_const.smul (h.sub measurable_id))


theorem compress_piece (ht : t<1) (y : Space n) (hy : ∀ x∈S, Y x=y) :
    volume S ≤ ENNReal.ofReal (((1-t)^n)⁻¹) * volume (flow Y t '' S) := by
  let U := (fun z => z + t • y) ⁻¹' (flow Y t '' S)
  have hs : S ⊆ (fun x => (1-t) • x) ⁻¹' U := by
    intro x hx
    exact ⟨x,hx,by rw [flow_eq,hy x hx]⟩
  have hp := sub_pos.mpr ht
  refine (measure_mono hs).trans_eq ?_
  rw [Measure.addHaar_preimage_smul _ hp.ne']
  unfold U
  rw [measure_preimage_add_right]
  simp [Space,finrank_euclideanSpace,abs_of_pos (inv_pos.mpr (pow_pos hp n))]

/-- Bounded compression is uniform in the number of selected points. -/
theorem compress (ht : t<1) (hY : Measurable Y) (hf : (range Y).Finite)
    (hs : MeasurableSet S) (hi : InjOn (flow Y t) S) :
    volume S ≤ ENNReal.ofReal (((1-t)^n)⁻¹) * volume (flow Y t '' S) := by
  let E := fun y => S ∩ Y ⁻¹' {y}
  let H := fun y => flow Y t '' E y
  have hm (y) : MeasurableSet (E y) := hs.inter (hY (measurableSet_singleton _))
  have hh (y) : MeasurableSet (H y) := (hm y).image_of_measurable_injOn
    (flow_meas hY t) (hi.mono inter_subset_left)
  have hd : (hf.toFinset : Set (Space n)).PairwiseDisjoint H := by
    intro y _ y' _ hy
    rw [Function.onFun,Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨u,hu,he⟩
    have e : u=x := hi hu.1 hx.1 he
    exact hy ((show Y x=y from hx.2).symm.trans (e ▸ (show Y u=y' from hu.2)))
  have hu : S ⊆ ⋃ y∈hf.toFinset, E y :=
    fun x hx => mem_iUnion₂.mpr ⟨Y x,hf.mem_toFinset.mpr (mem_range_self _),hx,rfl⟩
  have hv : (⋃ y∈hf.toFinset, H y) ⊆ flow Y t '' S :=
    iUnion₂_subset fun _ _ => image_mono inter_subset_left
  refine ((measure_mono hu).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (measure_mono hv) (zero_le _))
  rw [measure_biUnion_finset hd (fun y _ => hh y),Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => compress_piece ht y (fun _ hx => hx.2)

end Planar.OP
