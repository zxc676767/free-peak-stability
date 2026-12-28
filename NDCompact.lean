import NDLaw

/-! Positive superlevels and the attained peak for arbitrary s.
The finite-volume argument is applied to a single positive-volume
level, so no boundedness of the full positive set is needed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension
variable {n : ℕ} {s c : ℝ} {f : Space n → ℝ}

private lemma compact_core {A : Set (Space n)} (hm : MeasurableSet A)
    (hp : 0 < area A) (hf : volume A < ∞) :
    ∃ K ⊆ A, IsCompact K ∧ area A < (1+(1/2:ℝ)^n) * area K := by
  let b := (1/2:ℝ)^n
  have hb : 0 < b := by unfold b; positivity
  have hε : 0 < b*area A/(1+b) := by positivity
  obtain ⟨K, hK, hc, h⟩ := hm.exists_isCompact_lt_add hf.ne
    (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨K, hK, hc, ?_⟩
  have h' := (ENNReal.toReal_lt_toReal hf.ne
    (ENNReal.add_ne_top.mpr ⟨hc.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩)).mpr h
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h'
  change area A < area K + b*area A/(1+b) at h'
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at h'
  change area A < (1+b)*area K
  linarith only [h']

theorem compact_body {A : Set (Space n)} (ha : IsClosed A) (hv : Convex ℝ A)
    (hp : 0 < volume A) (hf : volume A < ∞) : IsCompact A := by
  obtain ⟨K,hK,hc,harea⟩ := compact_core ha.measurableSet
    (ENNReal.toReal_pos hp.ne' hf.ne) hf
  let T : Space n × Space n → Space n := fun p => (2:ℝ) • p.1 - p.2
  have hT : Continuous T := by unfold T; fun_prop
  apply ((hc.prod hc).image hT).of_isClosed_subset ha
  intro x hx
  have hd := dilate_compact hc x (1/2)
  have hi : ¬ Disjoint K (dilate K x (1/2)) := by
    intro hdis
    have hsub : K ∪ dilate K x (1/2) ⊆ A := by
      refine union_subset hK ?_
      rintro _ ⟨y,hy,rfl⟩
      exact hv (hK hy) hx (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (0:ℝ) ≤ 1-1/2) (by ring)
    have hle := measureReal_mono hsub hf.ne
    rw [measureReal_union hdis hd.measurableSet hc.measure_lt_top.ne hd.measure_lt_top.ne] at hle
    change area K + area (dilate K x (1/2)) ≤ area A at hle
    rw [area_dilate _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at hle
    linarith
  obtain ⟨y, hy, z, hz, he⟩ := not_disjoint_iff.mp hi
  refine ⟨(y,z), ⟨hy,hz⟩, ?_⟩
  rw [← he]
  simp only [T,hom,smul_add,smul_smul]
  norm_num

theorem Law.some_level (h : Law s f) :
    ∃ c : ℝ, 0 < c ∧ 0 < volume {x | c ≤ f x} := by
  have h₀ : 0 < ∫ x, f x := by rw [h.mass]; norm_num
  have hp := (integral_pos_iff_support_of_nonneg h.nonneg h.integrable).mp h₀
  have he : Function.support f ⊆ ⋃ k : ℕ, {x | 1 / ((k:ℝ)+1) ≤ f x} := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (h.nonneg x) (Ne.symm hx))
    exact mem_iUnion.mpr ⟨k,hk.le⟩
  obtain ⟨k,hk⟩ := exists_measure_pos_of_not_measure_iUnion_null (hp.trans_le (measure_mono he)).ne'
  exact ⟨1 / ((k:ℝ)+1),by positivity,hk⟩

theorem Law.compact_ge (h : Law s f) (hc : 0 < c) :
    IsCompact {x | c ≤ f x} := by
  obtain ⟨d,hd,hp⟩ := h.some_level
  have he : 0 < min c d := lt_min hc hd
  have hf : 0 < volume {x | min c d ≤ f x} :=
    hp.trans_le (measure_mono (fun _ hx => (min_le_right c d).trans hx))
  have hK := compact_body (h.usc.isClosed_preimage (min c d)) (h.convex_ge he)
    hf (h.integrable.measure_ge_lt_top he)
  exact hK.of_isClosed_subset (h.usc.isClosed_preimage c)
    (fun _ hx => (min_le_left c d).trans hx)

theorem Law.peak (h : Law s f) : ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z := by
  obtain ⟨c,hc,hp⟩ := h.some_level
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hp.ne'
  by_contra hn
  have hcover : {z | c ≤ f z} ⊆ ⋃ y : Space n, f ⁻¹' Iio (f y) := by
    intro z hz
    by_contra hbad
    have hm : ∀ y, f y ≤ f z := fun y => not_lt.mp fun hy =>
      hbad (mem_iUnion.mpr ⟨y,hy⟩)
    exact hn ⟨z,hc.trans_le hz,hm⟩
  obtain ⟨S,hS⟩ := (h.compact_ge hc).elim_finite_subcover
    (fun y => f ⁻¹' Iio (f y)) (fun y => h.usc.isOpen_preimage _) hcover
  obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hS hx)
  obtain ⟨z, hz, hm⟩ := S.exists_max_image f ⟨y,hy⟩
  have hzx : f x ≤ f z := by
    obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hS hx)
    exact (show f x < f w from he).le.trans (hm w hw)
  obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hS (le_trans hx hzx))
  exact not_lt.mpr (hm w hw) he

theorem Law.attained (h : Law s f) : ∃ z, f z = M f := by
  obtain ⟨z,_,hm⟩ := h.peak
  exact ⟨z,(IsGreatest.csSup_eq (s:=range f) ⟨mem_range_self z,by
    rintro _ ⟨x,rfl⟩; exact hm x⟩).symm⟩

theorem Law.M_eq (h : Law s f) : 0 < M f ∧ ∀ x, f x ≤ M f := by
  obtain ⟨z,hz,hm⟩ := h.peak
  have he : M f = f z := IsGreatest.csSup_eq ⟨mem_range_self z,by
    rintro _ ⟨x,rfl⟩; exact hm x⟩
  rw [he]
  exact ⟨hz,hm⟩

theorem Law.level_compact (h : Law s f) (y : ℝ) : IsCompact (level f y) :=
  h.compact_ge (mul_pos h.M_eq.1 (Real.exp_pos _))

theorem Law.level_convex (h : Law s f) (y : ℝ) : Convex ℝ (level f y) :=
  h.convex_ge (mul_pos h.M_eq.1 (Real.exp_pos _))

end Planar.ND