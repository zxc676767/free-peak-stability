import BLRealize
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open Dimension ND CX BP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {a t b : ℝ}

def part (X : Ω → ℝ) (t : ℝ) :=
  {x | X x ≤ t}.indicator (fun x => Real.exp (X x))

theorem part_int (h : Measurable X) (t : ℝ) : Integrable (part X t) μ := by
  refine (integrable_const (μ:=μ) (Real.exp t)).mono'
    ((h.exp.indicator (measurableSet_le h measurable_const)).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [part,indicator,mem_setOf_eq]
  split
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ‹_›
  · rw [norm_zero]
    exact (Real.exp_pos _).le

omit [IsProbabilityMeasure μ] in
theorem integral_part (h : Measurable X) (t : ℝ) :
    ∫ x, part X t x ∂μ = tilt μ X t := by
  rw [part, integral_indicator (measurableSet_le h measurable_const), tilt]

theorem cutoff (h : Measurable X) (he : ∀ s ≥ b, tilt μ X s = tilt μ X b) :
    ∀ᵐ x ∂μ, X x ≤ b := by
  have step (j : ℕ) : ∀ᵐ x ∂μ, X x ≤ b+(j:ℝ) → X x ≤ b := by
    let s := b+(j:ℝ)
    have hb : b ≤ s := le_add_of_nonneg_right (by positivity)
    have hp : ∀ᵐ x ∂μ, 0 ≤ part X s x - part X b x := by
      filter_upwards with x
      by_cases hx : X x ≤ b
      · simp [part,hx,hx.trans hb]
      · simp [part,hx,indicator]
        split <;> positivity
    have hz := (integral_eq_zero_iff_of_nonneg_ae hp
      ((part_int h s).sub (part_int h b))).mp
      (by rw [integral_sub (part_int h s) (part_int h b),
        integral_part h,integral_part h,he s hb,sub_self])
    filter_upwards [hz] with x hx
    intro hs
    by_contra hn
    change X x ≤ s at hs
    change part X s x - part X b x = 0 at hx
    simp [part,hs,hn] at hx
  filter_upwards [ae_all_iff.mpr step] with x hx
  obtain ⟨j,hj⟩ := exists_nat_gt (X x-b)
  exact hx j (by linarith)

theorem tilt_le_exp (h : Measurable X) (ht : t ≤ b) :
    tilt μ X t ≤ μ.real {x | X x ≤ t} * Real.exp b := by
  rw [← integral_part h, ← smul_eq_mul,
    ← integral_indicator_const _ (measurableSet_le h measurable_const)]
  apply integral_mono (part_int h t)
    ((integrable_const _).indicator (measurableSet_le h measurable_const))
  intro x
  by_cases hx : X x ≤ t
  · simp [part,hx,hx.trans ht]
  · simp [part,hx]

theorem le_tilt (h : Measurable X) (hn : ∀ᵐ x ∂μ, 0 ≤ X x) (t : ℝ) :
    μ.real {x | X x ≤ t} ≤ tilt μ X t := by
  rw [← integral_part h, ← integral_indicator_one (measurableSet_le h measurable_const)]
  apply integral_mono_ae ((integrable_const _).indicator (measurableSet_le h measurable_const))
    (part_int h t)
  filter_upwards [hn] with x hx
  by_cases hs : X x ≤ t
  · simp [part,hs]
    exact Real.one_le_exp_iff.mpr hx
  · simp [part,hs]

theorem tilt_unit (h : Measurable X) (hn : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hb : ∀ᵐ x ∂μ, X x ≤ b) :
    tilt μ X b ∈ Icc 1 (Real.exp b) := by
  have he : μ.real {x | X x ≤ b} = 1 := by
    rw [measureReal_def,show μ {x | X x ≤ b} = 1 from
      (mem_ae_iff_prob_eq_one (measurableSet_le h measurable_const)).mp hb,ENNReal.toReal_one]
  constructor
  · simpa only [he] using le_tilt h hn b
  · simpa only [he,one_mul] using tilt_le_exp (μ:=μ) h (le_refl b)

theorem tilt_sandwich (h : Measurable X) (hn : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hb : ∀ᵐ x ∂μ, X x ≤ b) (ht : t ≤ b) {r : ℝ}
    (hr : 0 ≤ r) (he : tilt μ X t = r * tilt μ X b) :
    r / Real.exp b ≤ μ.real {x | X x ≤ t} ∧
    μ.real {x | X x ≤ t} ≤ r * Real.exp b := by
  obtain ⟨hl,hu⟩ := tilt_unit h hn hb
  constructor
  · rw [div_le_iff₀ (Real.exp_pos _)]
    exact (le_mul_of_one_le_right hr hl).trans (he.symm.le.trans (tilt_le_exp h ht))
  · exact (le_tilt h hn t).trans (he.le.trans (mul_le_mul_of_nonneg_left hu hr))

end Planar.Z8B
