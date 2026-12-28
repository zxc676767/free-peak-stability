import MTCut

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

variable {d : ℝ → ℝ} {u t : ℝ}

theorem Dec.measure (h : Dec I d) (ht : t ∈ I) (hu : 0 < u) :
    (volume.restrict (Ioc 0 t)).real {x | u < d x} = min t (cutoff I d u) := by
  rw [measureReal_restrict_apply' measurableSet_Ioc]
  let V := {x | u < d x} ∩ Ioc 0 t
  let a := min t (cutoff I d u)
  have hp := le_min (h.dom.pos _ ht).le (h.cut_nn u)
  have hl : Ioo 0 a ⊆ V := by
    intro x hx
    have hy := lt_min_iff.mp hx.2
    rcases h.cut_spec u with h'|h'
    · exact (not_le.mpr hx.1 (hy.2.trans_eq h'.1).le).elim
    exact ⟨(h'.2.1 ⟨hx.1,hy.2⟩).2.2,hx.1,hy.1.le⟩
  have hr : V ⊆ Ioc 0 a := by
    intro x hx
    obtain ⟨y,_,hy⟩ := h.bdd u
    have hv : x ∈ sect I d u := ⟨h.dom.lower ht hx.2.1 hx.2.2,hu,hx.1⟩
    exact ⟨hx.2.1,le_min hx.2.2 (le_csSup ⟨y,hy⟩ hv)⟩
  have hb : volume V ≠ ⊤ := (measure_mono hr).trans_lt measure_Ioc_lt_top |>.ne
  have hl' := measureReal_mono hl hb
  have hr' := measureReal_mono (μ:=volume) hr (measure_Ioc_lt_top.ne)
  rw [Real.volume_real_Ioo,sub_zero,max_eq_left hp] at hl'
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left hp] at hr'
  exact le_antisymm hr' hl'

theorem Dec.layer (h : Dec I d) (ht : t ∈ I) (hi : IntegrableOn d (Ioc 0 t)) :
    IntegrableOn (fun u => min t (cutoff I d u)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), min t (cutoff I d u)) = ∫ x in Ioc 0 t, d x := by
  let μ := volume.restrict (Ioc 0 t)
  have hn : 0 ≤ᵐ[μ] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact h.nn x (h.dom.lower ht hx.1 hx.2)
  have hm : Measurable (fun u => min t (cutoff I d u)) := measurable_const.min h.cut_meas
  have hv := lintegral_eq_lintegral_meas_lt μ hn hi.aemeasurable
  constructor
  · refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun u =>
       le_min (h.dom.pos _ ht).le (h.cut_nn u)))]
    refine lt_of_eq_of_lt ?_ hi.integrable.lintegral_lt_top
    rw [hv]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [← h.measure ht hu]
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  · rw [hi.integrable.integral_eq_integral_meas_lt hn]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (h.measure ht hu).symm

end Planar.MT
