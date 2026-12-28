import Core
import Cut

/-! # Attainment of the cutoff model by a probability law -/

noncomputable section
open MeasureTheory Set

namespace Planar

/-- For a uniform point s in (0,1), the clipped reciprocal min(1,x/s)
has the strict distribution function hinge x on (0,1). -/
theorem hinge_law {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, μ.real (Iio t) = hinge x t) := by
  let A := fun s : ℝ => min 1 (x / s)
  have hm : Measurable A := by unfold A; fun_prop
  letI hu : IsProbabilityMeasure unitM := by
    constructor
    simp [unitM, Real.volume_Ioo]
  refine ⟨unitM.map A, isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · rw [ae_map_iff hm.aemeasurable (show MeasurableSet {t | t ∈ Icc (0:ℝ) 1} from
      measurableSet_Icc)]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact ⟨le_min zero_le_one (div_nonneg hx.1.le hs.1.le), min_le_left _ _⟩
  · intro t ht
    have he : (A ⁻¹' Iio t) ∩ Ioo 0 1 = Ioo (x / t) 1 := by
      ext s
      change (min 1 (x / s) < t ∧ (0 < s ∧ s < 1)) ↔ (x / t < s ∧ s < 1)
      rw [min_lt_iff, or_iff_right (not_lt_of_ge ht.2.le)]
      constructor
      · rintro ⟨hs,hp,hu'⟩
        exact ⟨(div_lt_iff₀ ht.1).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hs),hu'⟩
      · rintro ⟨hs,hu'⟩
        have hp := (div_pos hx.1 ht.1).trans hs
        exact ⟨(div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ht.1).mp hs),hp,hu'⟩
    rw [map_measureReal_apply hm measurableSet_Iio, measureReal_restrict_apply' measurableSet_Ioo,
      he, Real.volume_real_Ioo, hinge]


/-- All the scaled hinges in the equality classification are attained.
The bound on c keeps the clipping threshold at or below one. -/
theorem scaled_hinge_law {x c : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc : 0 < c) (hb : c * (1 - x) ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, μ.real (Iio t) = c * hinge x t) := by
  let A := fun s : ℝ => x / (max x (1 - s/c))
  have hm : Measurable A := by unfold A; fun_prop
  have hpos : ∀ s : ℝ, 0 < max x (1 - s/c) := fun s => hx.1.trans_le (le_max_left _ _)
  letI hu : IsProbabilityMeasure unitM := by
    constructor
    simp [unitM, Real.volume_Ioo]
  refine ⟨unitM.map A, isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · rw [ae_map_iff hm.aemeasurable (show MeasurableSet {t | t ∈ Icc (0:ℝ) 1} from
      measurableSet_Icc)]
    exact Filter.Eventually.of_forall (fun s =>
      ⟨(div_pos hx.1 (hpos s)).le, (div_le_one (hpos s)).mpr (le_max_left _ _)⟩)
  · intro t ht
    have htx : x < x/t := by
      simpa only [div_one] using div_lt_div_of_pos_left hx.1 ht.1 ht.2
    have hl : c * (1 - x/t) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left htx.le 1) hc.le).trans hb
    have he : (A ⁻¹' Iio t) ∩ Ioo 0 1 = Ioo 0 (c * (1 - x/t)) := by
      ext s
      change (x / max x (1 - s/c) < t ∧ (0 < s ∧ s < 1)) ↔ (0 < s ∧ s < c * (1-x/t))
      have he' : x / max x (1 - s/c) < t ↔ s < c * (1-x/t) := by
        rw [div_lt_iff₀ (hpos s), mul_comm t, ← div_lt_iff₀ ht.1, lt_max_iff,
          or_iff_right (not_lt_of_ge htx.le), lt_sub_comm, div_lt_iff₀ hc, mul_comm]
      rw [he']
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_le hl⟩⟩
    rw [map_measureReal_apply hm measurableSet_Iio, measureReal_restrict_apply' measurableSet_Ioo,
      he, Real.volume_real_Ioo, sub_zero, hinge, mul_max_of_nonneg _ _ hc.le, mul_zero]


/-- The conventional closed power expression for the coefficient off q = 1. -/
theorem sharpC_power {q : ℝ} (hq : 0 < q) (h : q ≠ 1) :
    sharpC q = q ^ ((-2 * q) / (1 - q)) := by
  have he : (-2 * q) / (1 - q) = (1 - 1 / (1 - q)) * 2 := by
    have hn := sub_ne_zero.mpr (Ne.symm h)
    field_simp
    ring_nf
    simp
  rw [sharpC, xi, if_neg h, he, Real.rpow_mul hq.le, Real.rpow_two,
    Real.rpow_sub hq, Real.rpow_one]

theorem sharpC_one : sharpC 1 = Real.exp 2 := by
  rw [sharpC, xi, if_pos rfl, Real.exp_neg, one_div, inv_inv, Real.exp_one_pow]
  norm_num

theorem rho_hinge_pos {q : ℝ} (hq : 0 < q) :
    0 < rho q (hinge (xi q)) := by
  have h := sharpC_gt hq
  have hx := (xi_mem hq).1
  unfold sharpC at h
  have ht : 1 + q < q / xi q := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (by linarith : 0 ≤ 1 + q)
      (div_pos hq hx).le)]
  rw [rho_hinge hq, sub_pos, div_lt_iff₀ hq]
  linarith [(lt_div_iff₀ hx).mp ht]

/-- The threshold is necessary and sufficient for a nontrivial scaled
cutoff model at the specified first moment. This statement does not
presuppose a minimizing density for smaller r. -/
theorem cutoff_feasible_iff {q r : ℝ} (hq : 0 < q) (hr : r < 1) :
    (∃ c : ℝ, 0 < c ∧ c * (1 - xi q) ≤ 1 ∧
      rho q (fun t => c * hinge (xi q) t) = 1 - r) ↔
    xi q / (q * (1 - xi q)) ≤ r := by
  have hx := sub_pos.mpr (xi_mem hq).2
  have hd := rho_hinge_pos hq
  have he : xi q / (q * (1 - xi q)) ≤ r ↔
      (1 - r) * (1 - xi q) ≤ rho q (hinge (xi q)) := by
    rw [div_le_iff₀ (mul_pos hq hx), rho_hinge hq, le_sub_comm,
      div_le_iff₀ hq]
    constructor <;> intro h <;> linarith
  rw [he]
  constructor
  · rintro ⟨c, -, hc, heq⟩
    rw [rho_mul] at heq
    rw [← heq]
    linarith [mul_le_mul_of_nonneg_right hc hd.le]
  · intro h
    refine ⟨(1 - r) / rho q (hinge (xi q)), div_pos (sub_pos.mpr hr) hd, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_one hd]
      exact h
    · rw [rho_mul, div_mul_cancel₀ _ hd.ne']

end Planar
