import Z9WD
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z9M
set_option maxHeartbeats 900000

private theorem head_cont {V : ℝ → ℝ} (hi : Integrable V unitM) :
    Continuous (fun p => -(∫ u in Iic p, V u ∂unitM)) := by
  have he : (fun p => ∫ u in Iic p, V u ∂unitM) =
      fun p => (∫ u in Iic (0:ℝ), V u ∂unitM) + ∫ u in (0:ℝ)..p, V u ∂unitM := by
    ext p
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  apply Continuous.neg
  rw [he]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) 0)

/-- The open interval of ranks suffices, even if the sign is constant a.e. -/
theorem sup_negative {V : ℝ → ℝ} (hi : Integrable V unitM)
    (hm : ∃ S : Set ℝ, (∀ᵐ u ∂unitM, u ∈ S) ∧ MonotoneOn V S) :
    (∫ u, Z9.partN V u ∂unitM) =
      ⨆ p : Ioo (0:ℝ) 1, -(∫ u in Iic (p:ℝ), V u ∂unitM) := by
  obtain ⟨S,hS,hM⟩ := hm
  let T := insert (0:ℝ) {u | u ∈ S ∧ u ∈ Ioo (0:ℝ) 1 ∧ V u < 0}
  let t := sSup T
  have hb : ∀ u ∈ T, u ≤ 1 := by
    rintro u (rfl|hu)
    · exact zero_le_one
    exact hu.2.1.2.le
  have hT : BddAbove T := ⟨1,fun u hu => hb u hu⟩
  have ht₀ : (0:ℝ) ∈ T := Or.inl rfl
  have ht : t ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_csSup hT ht₀,csSup_le ⟨_,ht₀⟩ hb⟩
  let H := fun p : ℝ => -(∫ u in Iic p, V u ∂unitM)
  have hH (p : ℝ) : H p = ∫ u, (Iic p).indicator (fun v => -V v) u ∂unitM := by
    rw [integral_indicator measurableSet_Iic,integral_neg]
  have he : (∫ u, Z9.partN V u ∂unitM) = H t := by
    rw [hH]
    apply integral_congr_ae
    have hI : ∀ᵐ u ∂unitM, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [hI,hS,measure_zero_iff_ae_nmem.mp (measure_singleton (μ:=unitM) t)]
      with u hu hs hn
    rcases lt_or_gt_of_ne (show u ≠ t from hn) with h|h
    · obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup ⟨_,ht₀⟩ h
      have hneg : V u < 0 := by
        rcases hv with rfl|hv
        · exact (hu.1.not_le hv'.le).elim
        exact (hM hs hv.1 hv'.le).trans_lt hv.2.2
      rw [Z9.partN,max_eq_left (neg_nonneg.mpr hneg.le),
        indicator_of_mem (show u ∈ Iic t from h.le)]
    have hpos : 0 ≤ V u := le_of_not_gt fun hh =>
      h.not_le (le_csSup hT (show u ∈ T from Or.inr ⟨hs,hu,hh⟩))
    rw [Z9.partN,max_eq_right (neg_nonpos.mpr hpos),
      indicator_of_not_mem (show u ∉ Iic t from h.not_le)]
  have hup (p : ℝ) : H p ≤ ∫ u, Z9.partN V u ∂unitM := by
    rw [hH]
    apply integral_mono (hi.neg.indicator measurableSet_Iic) (Z9.part_i hi).2
    intro u
    by_cases h : u ∈ Iic p
    · rw [indicator_of_mem h]; exact le_max_left _ _
    rw [indicator_of_not_mem h]; exact le_max_right _ _
  let J := fun p : Ioo (0:ℝ) 1 => H p
  haveI : Nonempty (Ioo (0:ℝ) 1) := ⟨⟨1/2,by norm_num⟩⟩
  have hb' : BddAbove (range J) := by
    refine ⟨∫ u, Z9.partN V u ∂unitM,?_⟩
    rintro _ ⟨p,rfl⟩
    exact hup p
  have hl : closure (Ioo (0:ℝ) 1) ⊆ {p | H p ≤ ⨆ z, J z} := by
    apply closure_minimal _ (isClosed_le (head_cont hi) continuous_const)
    exact fun p hp => le_ciSup hb' (⟨p,hp⟩ : Ioo (0:ℝ) 1)
  exact le_antisymm (he.trans_le (hl ht)) (ciSup_le fun p => hup p)

#print axioms sup_negative
end Planar.Z9M