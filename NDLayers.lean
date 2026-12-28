import NDSlices

/-! Fubini for the strict superlevels of normalized section volumes.
Truncation by one is necessary only for the target body. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

variable {n : ℕ} {K : Set (Split n)} {h : ℝ}

theorem layers (hk : IsCompact K) (hh : 0 < h) :
    IntegrableOn (width K h) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, width K h t) = ∫ x, min (height K x / h) 1 := by
  let S := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < min (height K p.2 / h) 1}
  have hm : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst
      ((((height_integral hk).1.comp measurable_snd).div_const h).min measurable_const))
  have hs : S ⊆ (Icc 0 1) ×ˢ (Prod.fst '' K) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hx
    exact ⟨⟨ht.le,hr.le⟩,super_bounded hh ht hl⟩
  let f := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const.mpr
      (Or.inr ((measure_mono hs).trans_lt
        (isCompact_Icc.prod (hk.image continuous_fst)).measure_lt_top)))
  have h₁ : (fun t => ∫ x, f (t,x)) = (Ioo (0:ℝ) 1).indicator (width K h) := by
    ext t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · have he : (fun x => f (t,x)) = (super K h t).indicator (fun _ => (1:ℝ)) := by
        ext x
        simp [f,indicator,S,super,lt_min_iff,ht.1,ht.2]
      have hme : MeasurableSet (super K h t) :=
        measurableSet_lt measurable_const ((height_integral hk).1.div_const h)
      rw [he,indicator_of_mem ht,integral_indicator_const _ hme,smul_eq_mul,mul_one]
      rfl
    · have he : (fun x => f (t,x)) = fun _ => (0:ℝ) := by
        ext x
        apply indicator_of_not_mem
        exact fun hx => ht ⟨hx.1,(lt_min_iff.mp hx.2).2⟩
      rw [he,integral_zero,indicator_of_not_mem ht]
  have h₂ : (fun x => ∫ t, f (t,x)) = fun x => min (height K x / h) 1 := by
    ext x
    have he : (fun t => f (t,x)) =
        (Ioo 0 (min (height K x / h) 1)).indicator (fun _ => (1:ℝ)) := by
      ext t
      simp [f,indicator,S]
    rw [he,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul,mul_one,
      Real.volume_real_Ioo_of_le (le_min (div_nonneg (show 0 ≤ height K x from measureReal_nonneg) hh.le) zero_le_one),
      sub_zero]
  rw [← integrable_indicator_iff measurableSet_Ioo,← integral_indicator measurableSet_Ioo,← h₁,← h₂]
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans (integral_prod_symm _ hi)⟩

theorem layer_bound (hk : IsCompact K) (hh : 0 < h) :
    (∫ t in Ioo (0:ℝ) 1, width K h t) ≤ volume.real K / h := by
  obtain ⟨_,hi,he⟩ := height_integral hk
  rw [(layers hk hh).2,← he,← integral_div]
  apply integral_mono _ (hi.div_const h) (fun _ => min_le_left _ _)
  refine (hi.div_const h).mono'
    ((((height_integral hk).1.div_const h).min measurable_const).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_min (div_nonneg (show 0 ≤ height K x from measureReal_nonneg) hh.le) zero_le_one)]
  exact min_le_left _ _

theorem layer_eq (hk : IsCompact K) (hp : 0 < peak K) :
    (∫ t in Ioo (0:ℝ) 1, width K (peak K) t) = volume.real K / peak K := by
  rw [(layers hk hp).2,← (height_integral hk).2.2,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  exact min_eq_left ((div_le_one hp).mpr (height_le_peak hk x))

end Planar.ND