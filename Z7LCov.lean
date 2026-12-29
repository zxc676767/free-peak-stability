import JASample
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000
local notation "I" => Ioo (0:ℝ) 1
local instance uprob : IsProbabilityMeasure unitM := ⟨by simp [unitM,Real.volume_Ioo]⟩
variable {X Y H W : ℝ → ℝ} {x y : ℝ}


theorem poscov (ix : Integrable X unitM) (iw : Integrable W unitM)
    (ip : Integrable (fun u => X u * W u) unitM)
    (zx : ∫ u, X u ∂unitM = 0) (zw : (∫ u, W u ∂unitM) ≤ 0)
    (mw : ∀ u ∈ I, ∀ v ∈ I, X u < X v → W v < 0 → W u ≤ W v) :
    0 ≤ ∫ u, X u * W u ∂unitM := by
  have ha : ∀ᵐ u ∂unitM, u ∈ I := ae_restrict_mem measurableSet_Ioo
  by_cases hn : ∃ u ∈ I, W u < 0
  swap
  · have hw : 0 ≤ᵐ[unitM] W := by
      filter_upwards [ha] with u hu
      exact le_of_not_gt fun h => hn ⟨u,hu,h⟩
    have he := (integral_eq_zero_iff_of_nonneg_ae hw iw).mp
      (le_antisymm zw (integral_nonneg_of_ae hw))
    apply integral_nonneg_of_ae
    filter_upwards [he] with u hu
    simp [hu]
  by_cases ht : ∃ v ∈ I, W v < 0 ∧ 0 < X v
  · obtain ⟨v,hv,hvw,hvx⟩ := ht
    by_cases hl : ∃ u ∈ I, X u < 0
    swap
    · have hx : 0 ≤ᵐ[unitM] X := by
        filter_upwards [ha] with u hu
        exact le_of_not_gt fun h => hl ⟨u,hu,h⟩
      have he := (integral_eq_zero_iff_of_nonneg_ae hx ix).mp zx
      apply integral_nonneg_of_ae
      filter_upwards [he] with u hu
      simp [hu]
    let A := W '' {u | u ∈ I ∧ X u < 0}
    have hbound (t) (ht : t ∈ I) (hxt : 0 ≤ X t) : ∀ w ∈ A, w ≤ W t := by
      rintro _ ⟨u,⟨hu,hxu⟩,rfl⟩
      rcases lt_or_ge (W t) 0 with h|h
      · exact mw u hu t ht (hxu.trans_le hxt) h
      exact ((mw u hu v hv (hxu.trans hvx) hvw).trans hvw.le).trans h
    have hb : BddAbove A := ⟨_,hbound v hv hvx.le⟩
    obtain ⟨u,hu,hxu⟩ := hl
    have hn' : A.Nonempty := ⟨_,u,⟨hu,hxu⟩,rfl⟩
    have hi := integral_mono_ae (ix.mul_const (sSup A)) ip (by
      filter_upwards [ha] with t ht'
      rcases lt_or_ge (X t) 0 with h|h
      · exact mul_le_mul_of_nonpos_left (le_csSup hb ⟨t,⟨ht',h⟩,rfl⟩) h.le
      exact mul_le_mul_of_nonneg_left (csSup_le hn' (hbound t ht' h)) h)
    rwa [integral_mul_const,zx,zero_mul] at hi
  let B := X '' {u | u ∈ I ∧ W u < 0}
  obtain ⟨u,hu,hwu⟩ := hn
  have hn' : B.Nonempty := ⟨_,u,⟨hu,hwu⟩,rfl⟩
  have hb : ∀ z ∈ B, z ≤ 0 := by
    rintro _ ⟨t,⟨ht',hw⟩,rfl⟩
    exact le_of_not_gt fun h => ht ⟨t,ht',hw,h⟩
  have hi := integral_mono_ae (iw.const_mul (sSup B)) ip (by
    filter_upwards [ha] with t ht'
    rcases lt_or_ge (W t) 0 with h|h
    · exact mul_le_mul_of_nonpos_right (le_csSup (show BddAbove B from ⟨_,hb⟩)
        ⟨t,⟨ht',h⟩,rfl⟩) h.le
    apply mul_le_mul_of_nonneg_right _ h
    apply csSup_le hn'
    rintro _ ⟨j,⟨hj,hw⟩,rfl⟩
    exact le_of_not_gt fun l => hw.not_le (h.trans (mw t ht' j hj l hw)))
  rw [integral_const_mul] at hi
  exact (mul_nonneg_of_nonpos_of_nonpos (csSup_le hn' hb) zw).trans hi

end Planar.Z7
