import CXEquality
/-! Geometric rigidity for the centered exponential inequality. All
submaximal superlevel sets must be dilates about a mode. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND
open Dimension CX Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

open Ref

def LinearLevels (s : ℝ) (f : Space n → ℝ) (z : Space n) : Prop :=
  f z = M f ∧ ∀ x y : ℝ, 0 < x → x < y →
    level f x = dilate (level f y) z (T s x / T s y)

variable {z : Space n} {x y : ℝ}

theorem Law.level_eq (h : Law s f) (hx : 0 < x)
    {K : Set (Space n)} (hk : IsCompact K) (hi : K ⊆ level f x)
    (he : volume.real (level f x) ≤ volume.real K) : level f x = K := by
  have hc := h.level_compact x
  have hv := h.level_convex x
  have hni : (interior (level f x)).Nonempty := by
    by_contra hn
    have hf := hv.addHaar_frontier volume
    rw [frontier,hc.isClosed.closure_eq,not_nonempty_iff_eq_empty.mp hn,diff_empty] at hf
    have hp := h.vol_pos hx
    simp [Measure.real,hf] at hp
  have hz : volume (level f x \ K) = 0 := by
    rw [measure_diff hi hk.measurableSet.nullMeasurableSet hk.measure_lt_top.ne,
      tsub_eq_zero_iff_le]
    exact (ENNReal.toReal_le_toReal hc.measure_lt_top.ne hk.measure_lt_top.ne).mp he
  have hs : interior (level f x) ⊆ K := by
    intro u hu
    by_contra hn
    have hp := (isOpen_interior.sdiff hk.isClosed).measure_pos volume
      (show (interior (level f x) \ K).Nonempty from ⟨u,hu,hn⟩)
    exact hp.ne' (measure_mono_null (diff_subset_diff_left interior_subset) hz)
  apply Subset.antisymm _ hi
  have hcl := closure_minimal hs hk.isClosed
  rwa [hv.closure_interior_eq_closure_of_nonempty_interior hni,hc.isClosed.closure_eq] at hcl

theorem Law.linear_of_mean (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : (∫ x,information f x ∂sampling f) = mu n s) (hz : f z = M f) :
    LinearLevels s f z := by
  refine ⟨hz,?_⟩
  intro x y hx hxy
  have hm := (h.mean_levels hn hs).mp he
  have hy := T_pos s (hx.trans hxy)
  have ha := (div_pos (T_pos s hx) hy).le
  have hb := sub_nonneg.mpr ((div_le_one hy).mpr ((T_strict s hxy).le))
  have hz' : z ∈ level f 0 := by simp [level,hz]
  apply h.level_eq hx (dilate_compact (h.level_compact y) z _)
  · rintro _ ⟨u,hu,rfl⟩
    exact h.level_mix ha hb (by ring) (by rw [T_zero,mul_zero,add_zero,div_mul_cancel₀ _ hy.ne'])
      u hu z hz'
  · change _ ≤ area (dilate _ _ _)
    rw [area_dilate _ _ ha,area]
    apply le_of_eq
    apply mul_left_cancel₀ h.M_eq.1.ne'
    rw [hm x hx, mul_left_comm (M f),hm y (hx.trans hxy),div_pow]
    field_simp
    ring

theorem LinearLevels.scale_volume (hl : LinearLevels s f z) (hx : 0 < x) (hy : 0 < y) :
    volume.real (level f x) * (T s y)^n = volume.real (level f y) * (T s x)^n := by
  have h1 (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      volume.real (level f a) * (T s b)^n = volume.real (level f b) * (T s a)^n := by
    have htb := T_pos s (ha.trans hab)
    change area (level f a) * _ = area (level f b) * _
    rw [hl.2 a b ha hab,area_dilate _ _ (div_pos (T_pos s ha) htb).le,div_pow]
    field_simp
    ring
  rcases lt_trichotomy x y with h|rfl|h
  · exact h1 x y hx h
  · rfl
  · exact (h1 y x hy h).symm

theorem Law.mean_of_linear (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hl : LinearLevels s f z) : (∫ x,information f x ∂sampling f) = mu n s := by
  letI := h.sampling_prob
  let g := p (sampling f) (information f)
  let k := p (cube n) (W n s)
  have he (t : ℝ) (ht : 0 < t) : g t * k 1 = k t * g 1 := by
    unfold g k
    rw [reference_density hs ht,reference_density hs zero_lt_one]
    simp only [p,tilt_info h]
    linear_combination (Real.exp (-t)*Real.exp (-1)*M f*normC n s) *
      hl.scale_volume ht zero_lt_one
  have e : (fun t => g t * k 1) =ᵐ[volume] fun t => k t * g 1 := by
    filter_upwards [ae_ne_real 0] with t ht
    rcases lt_or_gt_of_ne ht with h'|h'
    · unfold g k
      rw [p_zero (info_nn h) h',p_zero (Ref.W_nonneg hs) h',zero_mul,zero_mul]
    · exact he t h'
  have eb := integral_congr_ae e
  rw [integral_mul_const,integral_mul_const] at eb
  have eg : (∫ t, g t) = 1 := p_mass _ (info_meas h)
  have ek : (∫ t, k t) = 1 := p_mass _ (W_measurable n s)
  rw [eg,ek,one_mul,one_mul] at eb
  obtain ⟨_,_,hc⟩ := h.matching hn hs
  apply (h.mean_levels hn hs).mpr
  intro t ht
  have hc' := he t ht
  rw [← eb] at hc'
  have hh : g t = k t := mul_right_cancel₀ (hc.positive 1 zero_lt_one).ne' hc'
  unfold g k at hh
  rw [reference_density hs ht,p,tilt_info h] at hh
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hh

end Planar.ND
