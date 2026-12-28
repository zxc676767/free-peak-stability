import PRSection

/-! The distribution function of a projection has positive derivative
throughout the open projection interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}

def cum (K : Set (Split n)) (x : ℝ) := volume.real (below K x)

theorem Body.cum_primitive (h : Body K) : cum K = fun x => ∫ t in left K..x, height K t := by
  have hi := (height_integral h.compact).2.1
  have hl : (∫ t in Iic (left K), height K t) = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have e : slice K t = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ =>
      not_le_of_gt ht (h.fst_mem (show (t,y) ∈ K from hy)).1
    rw [height,e,measureReal_empty]
  ext x
  rw [cum,area_below h.compact,← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn
    hi.integrableOn,hl,sub_zero]

theorem Body.cum_left (h : Body K) : cum K (left K) = 0 := by
  simp only [h.cum_primitive,intervalIntegral.integral_same]

theorem Body.cum_right (h : Body K) : cum K (right K) = volume.real K := by
  simp only [h.cum_primitive,h.area_eq]

theorem Body.cum_cont (h : Body K) : Continuous (cum K) := by
  rw [h.cum_primitive]
  exact (height_integral h.compact).2.1.continuous_primitive _

theorem Body.cum_deriv (h : Body K) (hx : x ∈ Ioo (left K) (right K)) :
    HasDerivAt (cum K) (height K x) x := by
  rw [h.cum_primitive]
  exact intervalIntegral.integral_hasDerivAt_right (height_integral h.compact).2.1.intervalIntegrable
    (height_integral h.compact).1.stronglyMeasurable.stronglyMeasurableAtFilter
    (h.height_continuous.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem Body.cum_strict (h : Body K) : StrictMonoOn (cum K) (Icc (left K) (right K)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cum_cont.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(h.cum_deriv hx).deriv]
  exact h.height_pos hx

theorem Body.cum_mono (h : Body K) : Monotone (cum K) := by
  intro x y hxy
  exact measureReal_mono (fun _ hp => ⟨hp.1,le_trans hp.2 hxy⟩)
    (below_compact h.compact y).measure_lt_top.ne

theorem Body.cut (h : Body K) (hc : c ∈ Icc 0 (volume.real K)) :
    ∃ x ∈ Icc (left K) (right K), cum K x = c := by
  apply intermediate_value_Icc (sub_pos.mp h.width_pos).le h.cum_cont.continuousOn
  rw [h.cum_left,h.cum_right]
  exact hc

end Planar.PR