import BGDirection

/-! Projection cuts yield translated equality of the two bodies, via their centroids. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BG
open ND PR Dimension
variable {n : ℕ} {K L S : Set (Split n)} {a b : ℝ}

private theorem jacobian (E : (Split n) ≃L[ℝ] (Split n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : Set (Split n), volume.real (E '' K) = c * volume.real K := by
  let c := |LinearMap.det E.toLinearEquiv.toLinearMap|
  refine ⟨c,abs_pos.mpr E.toLinearEquiv.isUnit_det'.ne_zero,fun K => ?_⟩
  rw [Measure.real,Measure.real,Measure.addHaar_image_continuousLinearEquiv volume E K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

private theorem coord_cut (hr : Rigidity n) (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : volume.real K = volume.real L) (hs : volume.real S ≤ volume.real K)
    (E : (Split n) ≃L[ℝ] (Split n)) (t : ℝ) :
    volume.real {x ∈ K | (E x).1 - left (E '' K) ≤ t} =
    volume.real {x ∈ L | (E x).1 - left (E '' L) ≤ t} := by
  obtain ⟨c,hc0,heq⟩ := jacobian E
  have cv {A : Set (Split n)} (h : Convex ℝ A) : Convex ℝ (E '' A) :=
    h.linear_image E.toLinearEquiv.toLinearMap
  have bd {A : Set (Split n)} (h : Body A) : Body (E '' A) :=
    ⟨h.compact.image E.continuous, cv h.convex,by rw [heq]; exact mul_pos hc0 h.pos⟩
  have mix : Mix a b (E '' K) (E '' L) (E '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,hm x hx y hy,by rw [map_add,map_smul,map_smul]⟩
  have eq (A : Set (Split n)) : below (E '' A) (t+left (E '' A)) =
      E '' {x ∈ A | (E x).1 - left (E '' A) ≤ t} := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,sub_le_iff_le_add.mpr hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hx,sub_le_iff_le_add.mp hy⟩
  have h := hr (bd hk).compact (bd hl).compact (hc.image E.continuous)
    (bd hk).convex (bd hl).convex (cv hv) (bd hk).pos ha hb hab mix
    (by rw [heq,heq,he]) (by rw [heq,heq]; exact mul_le_mul_of_nonneg_left hs hc0.le) t
  rw [eq,eq,heq,heq] at h
  exact mul_left_cancel₀ hc0.ne' h

private theorem coord_mean (hr : Rigidity n) (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : volume.real K = volume.real L) (hs : volume.real S ≤ volume.real K)
    (f : (Split n) →L[ℝ] ℝ) (E : (Split n) ≃L[ℝ] (Split n)) (hf : ∀ x, (E x).1 = f x) :
    f (centroid K) - left (E '' K) = f (centroid L) - left (E '' L) := by
  let g := fun A : Set (Split n) => fun x : (Split n) => f x - left (E '' A)
  let ν := fun A : Set (Split n) => (volume.restrict A).map (g A)
  have mg (A) : Measurable (g A) := f.continuous.measurable.sub measurable_const
  have mfin {A : Set (Split n)} (h : Body A) : IsFiniteMeasure (ν A) := by
    letI : IsFiniteMeasure (volume.restrict A) :=
      isFiniteMeasure_restrict.mpr h.compact.measure_lt_top.ne
    unfold ν
    infer_instance
  letI := mfin hk
  letI := mfin hl
  have eq (A : Set (Split n)) (t : ℝ) :
      (ν A).real (Iic t) = volume.real {x ∈ A | (E x).1 - left (E '' A) ≤ t} := by
    unfold ν
    rw [map_measureReal_apply (mg A) measurableSet_Iic,
      measureReal_restrict_apply ((mg A) measurableSet_Iic),inter_comm]
    simp only [preimage,g,mem_Iic,hf]
    rfl
  have eqν : ν K = ν L := by
    apply Measure.ext_of_Iic
    intro t
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ν K).real (Iic t) = (ν L).real (Iic t)
    rw [eq,eq]
    exact coord_cut hr hk hl hc hv ha hb hab hm he hs E t
  have mean {A : Set (Split n)} (h : Body A) :
      f (centroid A) - left (E '' A) = (volume.real A)⁻¹ * ∫ x, x ∂ν A := by
    have hi : Integrable (fun x : (Split n) => x) (volume.restrict A) :=
      continuous_id.continuousOn.integrableOn_compact h.compact
    have hif : Integrable (fun x : (Split n) => f x) (volume.restrict A) :=
      f.continuous.continuousOn.integrableOn_compact h.compact
    have hconst : Integrable (fun _ : (Split n) => left (E '' A)) (volume.restrict A) :=
      integrableOn_const.mpr (Or.inr h.compact.measure_lt_top)
    unfold ν
    rw [integral_map (f:=fun x : ℝ => x) (mg A).aemeasurable measurable_id.aestronglyMeasurable]
    unfold g
    rw [integral_sub hif hconst, setIntegral_const, f.integral_comp_comm hi, centroid,
      map_smul, smul_eq_mul, smul_eq_mul]
    change _ = (volume.real A)⁻¹ * (_ - volume.real A * _)
    rw [mul_sub, ← mul_assoc,inv_mul_cancel₀ h.pos.ne',one_mul]
  rw [mean hk,mean hl,eqν,he]

theorem translated_mem (hr : Rigidity n) (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : volume.real K = volume.real L) (hs : volume.real S ≤ volume.real K) {x : (Split n)} (hx : x ∈ K) :
    x + (centroid L - centroid K) ∈ L := by
  by_contra hn
  obtain ⟨f,u,hfu,hu⟩ := geometric_hahn_banach_point_closed hl.convex hl.compact.isClosed hn
  have hf : f ≠ 0 := by
    obtain ⟨y,hy⟩ := hl.nonempty
    intro e
    have h := hfu.trans (hu y hy)
    simp [e] at h
  obtain ⟨E,hE⟩ := direction f hf
  have em := coord_mean hr hk hl hc hv ha hb hab hm he hs f E hE
  have hbL : Body (E '' L) := by
    obtain ⟨c,hc0,heq⟩ := jacobian E
    exact ⟨hl.compact.image E.continuous,hl.convex.linear_image E.toLinearEquiv.toLinearMap,
      by rw [heq]; exact mul_pos hc0 hl.pos⟩
  obtain ⟨_,⟨y,hy,rfl⟩,ey⟩ := hbL.left_mem
  have hx' : left (E '' K) ≤ (E x).1 :=
    csInf_le ((hk.compact.image E.continuous).image continuous_fst).bddBelow
      (mem_image_of_mem _ (mem_image_of_mem E hx))
  rw [hE] at hx' ey
  rw [map_add,map_sub] at hfu
  linarith only [em,he,ey,hx',hfu,hu y hy]

/-- Brunn–Minkowski rigidity for equal volumes, from projection cuts. -/
theorem split_rigidity (hr : Rigidity n) (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : volume.real K = volume.real L) (hs : volume.real S ≤ volume.real K) :
    L = (fun x => x + (centroid L - centroid K)) '' K := by
  have hm' : Mix b a L K S := fun y hy x hx => by rw [add_comm]; exact hm x hx y hy
  ext y
  constructor
  · intro hy
    refine ⟨_,translated_mem hr hl hk hc hv hb ha ((add_comm _ _).trans hab)
      hm' he.symm (hs.trans_eq he) hy,?_⟩
    simp [add_assoc]
  · rintro ⟨x,hx,rfl⟩
    exact translated_mem hr hk hl hc hv ha hb hab hm he hs hx

end Planar.BG
