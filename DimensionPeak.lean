import LeastDimension

/-! Finite positive support volume and a pointwise peak in every Euclidean
dimension. A compact core and its half-size translate must intersect. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Planar.Dimension
variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

def positive (f : Space n → ℝ) := {x | 0 < f x}
def area (K : Set (Space n)) := volume.real K
def hom (z : Space n) (r : ℝ) (x : Space n) := r • x + (1-r) • z
def dilate (K : Set (Space n)) (z : Space n) (r : ℝ) := hom z r '' K

theorem hom_eq (z : Space n) (r : ℝ) : hom z r = AffineMap.homothety z r := by
  ext x i
  simp [hom,AffineMap.homothety_apply]
  ring

theorem dilate_compact {K : Set (Space n)} (h : IsCompact K) (z : Space n) (r : ℝ) :
    IsCompact (dilate K z r) :=
  h.image (show Continuous (hom z r) by unfold hom; fun_prop)

theorem area_dilate (K : Set (Space n)) (z : Space n) {r : ℝ} (hr : 0 ≤ r) :
    area (dilate K z r) = r^n * area K := by
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [area,area,dilate,hom_eq,Measure.real,Measure.real,
    Measure.addHaar_image_homothety volume z r K,hd,abs_of_nonneg (pow_nonneg hr _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem Density.support_pos (h : Density s f) : 0 < volume (positive f) := by
  have h1 : 0 < ∫ x, f x := by rw [h.mass]; norm_num
  have hs := (integral_pos_iff_support_of_nonneg h.nonneg h.integrable).mp h1
  apply hs.trans_le
  apply measure_mono
  exact fun x hx => lt_of_le_of_ne (h.nonneg x) (Ne.symm hx)

theorem Density.support_finite (h : Density s f) (hs : 0 < s) :
    volume (positive f) < ∞ := by
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero h.support_pos.ne'
  have hz₀ : 0 < f z := hz
  let c := ((f z)^s/2)^(s⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have he : dilate (positive f) z (1/2) ⊆ {x | c ≤ f x} := by
    rintro _ ⟨x,hx,rfl⟩
    apply (Real.rpow_le_rpow_iff hc.le (h.nonneg _) hs).mp
    have h₁ := h.concave.2 hx hz (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1-1/2 by norm_num) (by ring)
    simp only [smul_eq_mul] at h₁
    unfold c hom
    rw [Real.rpow_inv_rpow (by positivity) hs.ne']
    linarith only [h₁, Real.rpow_nonneg (h.nonneg x) s]
  have hfin := lt_of_le_of_lt (measure_mono he) (h.integrable.measure_ge_lt_top hc)
  rw [dilate, hom_eq, Measure.addHaar_image_homothety] at hfin
  by_contra hn
  exact hfin.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨by positivity, top_unique (not_lt.mp hn)⟩))

theorem Density.area_pos (h : Density s f) (hs : 0 < s) :
    0 < area (positive f) :=
  ENNReal.toReal_pos h.support_pos.ne' (h.support_finite hs).ne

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

theorem Density.compact (h : Density s f) (hs : 0 < s) :
    IsCompact (closure (positive f)) := by
  obtain ⟨K,hK,hc,harea⟩ := compact_core
    (measurableSet_lt measurable_const h.usc.measurable) (h.area_pos hs) (h.support_finite hs)
  change area (positive f) < (1+(1/2:ℝ)^n) * area K at harea
  let T : Space n × Space n → Space n := fun p => (2:ℝ) • p.1 - p.2
  have hT : Continuous T := by unfold T; fun_prop
  apply ((hc.prod hc).image hT).closure_of_subset
  intro x hx
  have hd := dilate_compact hc x (1/2)
  have hi : ¬ Disjoint K (dilate K x (1/2)) := by
    intro hdis
    have hsub : K ∪ dilate K x (1/2) ⊆ positive f := by
      refine union_subset hK ?_
      rintro _ ⟨y,hy,rfl⟩
      exact h.concave.1 (hK hy) hx (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (0:ℝ) ≤ 1-1/2) (by ring)
    have hle := measureReal_mono hsub (h.support_finite hs).ne
    rw [measureReal_union hdis hd.measurableSet hc.measure_lt_top.ne hd.measure_lt_top.ne] at hle
    change area K + area (dilate K x (1/2)) ≤ area (positive f) at hle
    rw [area_dilate _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at hle
    linarith
  obtain ⟨y, hy, z, hz, he⟩ := not_disjoint_iff.mp hi
  refine ⟨(y,z), ⟨hy,hz⟩, ?_⟩
  rw [← he]
  simp only [T,hom,smul_add,smul_smul]
  norm_num

theorem Density.peak (h : Density s f) (hs : 0 < s) :
    ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h.support_pos.ne'
  have hx₀ : 0 < f x := hx
  by_contra hn
  have hcover : closure (positive f) ⊆ ⋃ y : Space n, f ⁻¹' Iio (f y) := by
    intro z _
    by_contra hbad
    have hm : ∀ y, f y ≤ f z := fun y => not_lt.mp fun hy =>
      hbad (mem_iUnion.mpr ⟨y,hy⟩)
    exact hn ⟨z,hx₀.trans_le (hm x),hm⟩
  obtain ⟨S,hS⟩ := (h.compact hs).elim_finite_subcover
    (fun y => f ⁻¹' Iio (f y)) (fun y => h.usc.isOpen_preimage _) hcover
  obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hS (subset_closure hx))
  obtain ⟨z,hz,hm⟩ := S.exists_max_image f ⟨y,hy⟩
  have hzx : f x ≤ f z := by
    obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hS (subset_closure hx))
    exact (show f x < f w from he).le.trans (hm w hw)
  have hz' : z ∈ positive f := hx₀.trans_le hzx
  obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hS (subset_closure hz'))
  exact not_lt.mpr (hm w hw) he

end Planar.Dimension
