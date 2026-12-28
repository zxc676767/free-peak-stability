import PlaneShape

/-! The unnormalized planar inequality and its strict positive-area equality case.
A homothety mapping the body into itself has its center in the body, possibly
on the boundary. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Geometry

variable {K L S : Set Plane} {a b r s A : ℝ}

theorem Body.interior_nonempty (h : Body K) : (interior K).Nonempty := by
  by_contra hn
  have he := h.convex.addHaar_frontier volume
  rw [frontier,h.compact.isClosed.closure_eq,not_nonempty_iff_eq_empty.mp hn,diff_empty] at he
  have hp := h.pos
  simp [area,Measure.real,he] at hp

theorem Body.eq_of_subset (h : Body S) (hk : IsCompact K) (hsub : K ⊆ S)
    (he : area S ≤ area K) : S = K := by
  have hz : volume (S \ K) = 0 := by
    rw [measure_diff hsub hk.measurableSet.nullMeasurableSet hk.measure_lt_top.ne,
      tsub_eq_zero_iff_le]
    exact (ENNReal.toReal_le_toReal h.compact.measure_lt_top.ne hk.measure_lt_top.ne).mp he
  have hi : interior S ⊆ K := by
    intro x hx
    by_contra hn
    have p := (isOpen_interior.sdiff hk.isClosed).measure_pos volume (show
      (interior S \ K).Nonempty from ⟨x,hx,hn⟩)
    exact p.ne' (measure_mono_null (diff_subset_diff_left interior_subset) hz)
  apply Subset.antisymm _ hsub
  have hcl := closure_minimal hi hk.isClosed
  rwa [h.convex.closure_interior_eq_closure_of_nonempty_interior h.interior_nonempty,
    h.compact.isClosed.closure_eq] at hcl

theorem Body.center_mem (h : Body K) {z : Plane} (hr : r < 1)
    (hs : Geometry.dilate K z r ⊆ K) : z ∈ K := by
  by_contra hz
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed h.convex h.compact.isClosed hz
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMinOn h.nonempty f.continuous.continuousOn
  have e : f x ≤ f (hom z r x) := hm (hs (mem_image_of_mem _ hx))
  rw [hom,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  linarith only [e,mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hf.trans (hu x hx)))]

theorem Body.center_unique (h : Body K) {z w : Plane} (hr : r ∈ Ico (0:ℝ) 1)
    (he : Geometry.dilate K z r = Geometry.dilate K w r) : z = w := by
  by_contra hn
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_point hn
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMinOn h.nonempty f.continuous.continuousOn
  have hx' : hom z r x ∈ Geometry.dilate K w r := he ▸ mem_image_of_mem _ hx
  obtain ⟨y,hy,ey⟩ := hx'
  have e := congrArg f ey
  simp only [hom,map_add,map_smul,smul_eq_mul] at e
  linarith only [e,mul_lt_mul_of_pos_left hf (sub_pos.mpr hr.2),
    mul_le_mul_of_nonneg_left (show f x ≤ f y from hm hy) hr.1]

private theorem normalize_mix (hr : 0 < r) (hs : 0 < s) (hd : 0 < a*r+b*s)
    (hm : Mix a b K L S) :
    Mix (a*r/(a*r+b*s)) (b*s/(a*r+b*s)) (dilate K 0 r⁻¹) (dilate L 0 s⁻¹)
      (dilate S 0 (a*r+b*s)⁻¹) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine ⟨_,hm x hx y hy,?_⟩
  simp only [hom,smul_zero,add_zero,smul_add,smul_smul]
  congr 2 <;> field_simp <;> ring

private theorem normalize_area (hk : Body K) (hr : 0 < r) (h : area K = r^2*A) :
    Body (dilate K 0 r⁻¹) ∧ area (dilate K 0 r⁻¹) = A := by
  refine ⟨hk.dilate _ (inv_pos.mpr hr),?_⟩
  rw [area_dilate,h]
  field_simp

theorem normalized_bound (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (hK : area K = r^2*A) (hL : area L = s^2*A)
    (hm : Mix a b K L S) : (a*r+b*s)^2*A ≤ area S := by
  obtain ⟨hk',he⟩ := normalize_area hk hr hK
  obtain ⟨hl',hf⟩ := normalize_area hl hs hL
  have hd : 0 < a*r+b*s := by positivity
  have h := (equal_area_bound hk' hl' (dilate_compact hc _ _) (dilate_convex hv _ _)
    (div_pos (mul_pos ha hr) hd) (div_pos (mul_pos hb hs) hd)
    (by rw [← add_div,div_self hd.ne']) (normalize_mix hr hs hd hm) (he.trans hf.symm)).1
  rw [he, area_dilate, inv_pow,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hd),mul_comm] at h
  exact h

theorem brunn_minkowski (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hm : Mix a b K L S) :
    (a*√(area K)+b*√(area L))^2 ≤ area S := by
  simpa only [mul_one] using normalized_bound (A:=1) hk hl hc hv ha hb
    (Real.sqrt_pos_of_pos hk.pos) (Real.sqrt_pos_of_pos hl.pos)
    (by rw [Real.sq_sqrt hk.pos.le,mul_one]) (by rw [Real.sq_sqrt hl.pos.le,mul_one]) hm

/-- A vanishing normalized excess makes the smaller body a homothetic copy.
The normalization, the translation, and the recovery of the center are explicit. -/
theorem homothety_of_equality (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hm : Mix a b K L S)
    (hr : r ∈ Ioo (0:ℝ) 1) (he : area L = r^2 * area K)
    (hs : area S ≤ (a+b*r)^2 * area K) :
    ∃ z : Plane, L = dilate K z r := by
  obtain ⟨hk',he'⟩ := normalize_area (A:=area K) hk zero_lt_one (by ring)
  obtain ⟨hl',hf⟩ := normalize_area hl hr.1 he
  have hd : 0 < a*1+b*r := add_pos (mul_pos ha zero_lt_one) (mul_pos hb hr.1)
  have hs' : area (dilate S 0 (a*1+b*r)⁻¹) ≤ area (dilate K 0 (1:ℝ)⁻¹) := by
    rw [he',area_dilate,inv_pow,← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hd),
      mul_one,mul_comm (area K)]
    exact hs
  have h := equal_area_rigidity hk' hl' (dilate_compact hc _ _) (dilate_convex hv _ _)
    (div_pos (mul_pos ha zero_lt_one) hd) (div_pos (mul_pos hb hr.1) hd)
    (by rw [← add_div,div_self hd.ne']) (normalize_mix zero_lt_one hr.1 hd hm)
    (he'.trans hf.symm) hs'
  rw [inv_one,dilate_one] at h
  let d := centroid (dilate L 0 r⁻¹) - centroid K
  let z := (1-r)⁻¹ • (r • d)
  have ez : (1-r) • z = r • d := smul_inv_smul₀ (sub_pos.mpr hr.2).ne' _
  refine ⟨z,?_⟩
  change dilate L 0 r⁻¹ = (fun x => x + d) '' K at h
  have ee (y x : Plane) : hom 0 r⁻¹ y = x+d ↔ y = hom z r x := by
    simp only [hom,ez,smul_zero,add_zero,← smul_add]
    exact inv_smul_eq_iff₀ hr.1.ne'
  ext y
  constructor
  · intro hy
    have hmem : hom 0 r⁻¹ y ∈ (fun x => x+d) '' K := h ▸ mem_image_of_mem _ hy
    obtain ⟨x,hx,hex⟩ := hmem
    exact ⟨x,hx,((ee y x).mp hex.symm).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have hmem : x+d ∈ dilate L 0 r⁻¹ := h.symm ▸ mem_image_of_mem (fun v => v+d) hx
    obtain ⟨y,hy,hey⟩ := hmem
    exact (ee y x).mp hey ▸ hy

end Planar.Geometry
