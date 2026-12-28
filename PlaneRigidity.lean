import PlaneCuts

/-! Every linear coordinate of two normalized equality bodies has the
same law after centering. Hahn–Banach separation then identifies the bodies. -/

noncomputable section
open MeasureTheory Set Filter
namespace Planar.Geometry
variable {K L S : Set Plane} {a b : ℝ}

scoped instance planeHaar : (volume : Measure Plane).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

def centroid (K : Set Plane) := (area K)⁻¹ • ∫ x in K, x

private theorem coordinates (f : Plane →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ E : Plane ≃L[ℝ] Plane, ∀ x, (E x).1 = f x := by
  have expr (x : Plane) : f x = x.1 * f (1,0) + x.2 * f (0,1) := by
    calc
      f x = f (x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : f (1,0) = 0
  · have h' : f (0,1) ≠ 0 := by
      intro h'
      apply hf
      apply ContinuousLinearMap.ext
      intro x
      rw [expr,h,h']
      simp
    let g : Plane →ₗ[ℝ] Plane := f.toLinearMap.prod (LinearMap.fst ℝ ℝ ℝ)
    have hi : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      have hx0 : f x = 0 := congrArg Prod.fst hx
      have hx1 : x.1 = 0 := congrArg Prod.snd hx
      rw [expr,hx1,zero_mul,zero_add] at hx0
      exact Prod.ext hx1 ((mul_eq_zero.mp hx0).resolve_right h')
    exact ⟨(LinearEquiv.ofInjectiveEndo g hi).toContinuousLinearEquiv,fun _ => rfl⟩
  · let g : Plane →ₗ[ℝ] Plane := f.toLinearMap.prod (LinearMap.snd ℝ ℝ ℝ)
    have hi : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      have hx0 : f x = 0 := congrArg Prod.fst hx
      have hx1 : x.2 = 0 := congrArg Prod.snd hx
      rw [expr,hx1,zero_mul,add_zero] at hx0
      exact Prod.ext ((mul_eq_zero.mp hx0).resolve_right h) hx1
    exact ⟨(LinearEquiv.ofInjectiveEndo g hi).toContinuousLinearEquiv,fun _ => rfl⟩

private theorem jacobian (E : Plane ≃L[ℝ] Plane) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : Set Plane, area (E '' K) = c * area K := by
  let c := |LinearMap.det E.toLinearEquiv.toLinearMap|
  refine ⟨c,abs_pos.mpr E.toLinearEquiv.isUnit_det'.ne_zero,fun K => ?_⟩
  rw [area,area,Measure.real,Measure.real,Measure.addHaar_image_continuousLinearEquiv volume E K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

private theorem coord_cut (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K)
    (E : Plane ≃L[ℝ] Plane) (t : ℝ) :
    area {x ∈ K | (E x).1 - left (E '' K) ≤ t} =
    area {x ∈ L | (E x).1 - left (E '' L) ≤ t} := by
  obtain ⟨c,hc0,heq⟩ := jacobian E
  have cv {A : Set Plane} (h : Convex ℝ A) : Convex ℝ (E '' A) :=
    h.linear_image E.toLinearEquiv.toLinearMap
  have bd {A : Set Plane} (h : Body A) : Body (E '' A) :=
    ⟨h.compact.image E.continuous, cv h.convex,by rw [heq]; exact mul_pos hc0 h.pos⟩
  have mix : Mix a b (E '' K) (E '' L) (E '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,hm x hx y hy,by rw [map_add,map_smul,map_smul]⟩
  have eq (A : Set Plane) : below (E '' A) (t+left (E '' A)) =
      E '' {x ∈ A | (E x).1 - left (E '' A) ≤ t} := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,sub_le_iff_le_add.mpr hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hx,sub_le_iff_le_add.mp hy⟩
  have h := cut_rigidity (bd hk) (bd hl) (hc.image E.continuous) (cv hv) ha hb hab mix
    (by rw [heq,heq,he]) (by rw [heq,heq]; exact mul_le_mul_of_nonneg_left hs hc0.le) t
  rw [eq,eq,heq,heq] at h
  exact mul_left_cancel₀ hc0.ne' h

private theorem coord_mean (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K)
    (f : Plane →L[ℝ] ℝ) (E : Plane ≃L[ℝ] Plane) (hf : ∀ x, (E x).1 = f x) :
    f (centroid K) - left (E '' K) = f (centroid L) - left (E '' L) := by
  let g := fun A : Set Plane => fun x : Plane => f x - left (E '' A)
  let ν := fun A : Set Plane => (volume.restrict A).map (g A)
  have mg (A) : Measurable (g A) := f.continuous.measurable.sub measurable_const
  have mfin {A : Set Plane} (h : Body A) : IsFiniteMeasure (ν A) := by
    letI : IsFiniteMeasure (volume.restrict A) :=
      isFiniteMeasure_restrict.mpr h.compact.measure_lt_top.ne
    unfold ν
    infer_instance
  letI := mfin hk
  letI := mfin hl
  have eq (A : Set Plane) (t : ℝ) :
      (ν A).real (Iic t) = area {x ∈ A | (E x).1 - left (E '' A) ≤ t} := by
    unfold ν
    rw [map_measureReal_apply (mg A) measurableSet_Iic,
      measureReal_restrict_apply ((mg A) measurableSet_Iic),inter_comm]
    simp only [area,preimage,g,mem_Iic,hf]
    rfl
  have eqν : ν K = ν L := by
    apply Measure.ext_of_Iic
    intro t
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ν K).real (Iic t) = (ν L).real (Iic t)
    rw [eq,eq]
    exact coord_cut hk hl hc hv ha hb hab hm he hs E t
  have mean {A : Set Plane} (h : Body A) :
      f (centroid A) - left (E '' A) = (area A)⁻¹ * ∫ x, x ∂ν A := by
    have hi : Integrable (fun x : Plane => x) (volume.restrict A) :=
      continuous_id.continuousOn.integrableOn_compact h.compact
    have hif : Integrable (fun x : Plane => f x) (volume.restrict A) :=
      f.continuous.continuousOn.integrableOn_compact h.compact
    have hconst : Integrable (fun _ : Plane => left (E '' A)) (volume.restrict A) :=
      integrableOn_const.mpr (Or.inr h.compact.measure_lt_top)
    unfold ν
    rw [integral_map (f:=fun x : ℝ => x) (mg A).aemeasurable measurable_id.aestronglyMeasurable]
    unfold g
    rw [integral_sub hif hconst, setIntegral_const, f.integral_comp_comm hi, centroid,
      map_smul, smul_eq_mul, smul_eq_mul]
    change _ = (area A)⁻¹ * (_ - area A * _)
    rw [mul_sub, ← mul_assoc,inv_mul_cancel₀ h.pos.ne',one_mul]
  rw [mean hk,mean hl,eqν,he]

theorem translated_mem (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K) {x : Plane} (hx : x ∈ K) :
    x + (centroid L - centroid K) ∈ L := by
  by_contra hn
  obtain ⟨f,u,hfu,hu⟩ := geometric_hahn_banach_point_closed hl.convex hl.compact.isClosed hn
  have hf : f ≠ 0 := by
    obtain ⟨y,hy⟩ := hl.nonempty
    intro e
    have h := hfu.trans (hu y hy)
    simp [e] at h
  obtain ⟨E,hE⟩ := coordinates f hf
  have em := coord_mean hk hl hc hv ha hb hab hm he hs f E hE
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

/-- Planar Brunn–Minkowski rigidity for equal areas, from projection cuts. -/
theorem equal_area_rigidity (hk : Body K) (hl : Body L) (hc : IsCompact S)
    (hv : Convex ℝ S) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hm : Mix a b K L S)
    (he : area K = area L) (hs : area S ≤ area K) :
    L = (fun x => x + (centroid L - centroid K)) '' K := by
  have hm' : Mix b a L K S := fun y hy x hx => by rw [add_comm]; exact hm x hx y hy
  ext y
  constructor
  · intro hy
    refine ⟨_,translated_mem hl hk hc hv hb ha ((add_comm _ _).trans hab)
      hm' he.symm (hs.trans_eq he) hy,?_⟩
    simp [add_assoc]
  · rintro ⟨x,hx,rfl⟩
    exact translated_mem hk hl hc hv ha hb hab hm he hs hx

end Planar.Geometry
