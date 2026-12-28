import TwoCenters

/-! The description of all minimizers in (8.9) using the intermediate
body B, as in the manuscript. The case p = 0 is included. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta Compare

def paperLevels (K B : Set Plane) (y : Plane) (b t : ℝ) : Set Plane :=
  if t ≤ b then {v | ∃ x ∈ K, ∃ u ∈ B, (1-t/b) • x + (t/b) • u = v}
  else dilate B y ((1-t)/(1-b))

def PaperFamily (s p b : ℝ) (f : Plane → ℝ) : Prop :=
  ∃ K B : Set Plane, Body K ∧ B ⊆ K ∧
    (∃ v : Plane, B = (fun x : Plane => (1-p*b) • x + v) '' K) ∧
    ∃ y : Plane, dilate K y (1-b) ⊆ B ∧ f = fromShape s (roof (paperLevels K B y b))

variable {K B : Set Plane} {z y : Plane} {p b t q r H s : ℝ} {f : Plane → ℝ}

theorem top_mem_iff (hk : Body K) (hz : z ∈ K)
    (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    y ∈ early K z p 1 ↔ dilate K y (1-b) ⊆ early K z p b := by
  constructor
  · intro hy
    have h := (joined_tower hk hz hp hb hy).mix 0 (left_mem_Icc.mpr zero_le_one) 1
      (right_mem_Icc.mpr zero_le_one) (1-b) b (sub_nonneg.mpr hb.2.le) hb.1.le (by ring)
    rw [mul_zero,zero_add,mul_one,joined_zero hk hz hp hb hy,joined_one hk hz hp hb hy,
      joined_left hk hz hp hb hy (right_mem_Icc.mpr hb.1.le)] at h
    rintro _ ⟨x,hx,rfl⟩
    simpa only [hom,sub_sub_cancel] using h x hx y (mem_singleton y)
  · intro hs
    rw [early,mul_one]
    exact top_mem hk hp hb hs

/-- A compact nonempty body cannot contain a nonzero translate of itself. -/
theorem Body.self_translate (hk : Body K) {v : Plane}
    (hs : (fun x : Plane => x + v) '' K ⊆ K) : v = 0 := by
  let F := fun x : Plane => x.1*v.1 + x.2*v.2
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨x,hx,hm⟩ := hk.compact.exists_isMaxOn hk.nonempty hc.continuousOn
  have h : F (x+v) ≤ F x := hm (hs (mem_image_of_mem _ hx))
  simp only [F, Prod.fst_add, Prod.snd_add] at h
  ext
  · change v.1 = 0
    nlinarith [sq_nonneg v.2]
  · change v.2 = 0
    nlinarith [sq_nonneg v.1]

/-- Recenter a translate of the scaled body, including the no-shrinkage case. -/
theorem translated_early_iff (hk : Body K) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    (B ⊆ K ∧ ∃ v : Plane, B = (fun x : Plane => (1-p*b) • x + v) '' K) ↔
    ∃ z ∈ K, B = early K z p b := by
  constructor
  · rintro ⟨hs,v,he⟩
    rcases hp.1.eq_or_lt with h|h
    · subst p
      simp only [zero_mul,sub_zero,one_smul] at he
      have ht := hk.self_translate (v := v) (by rw [← he]; exact hs)
      obtain ⟨z,hz⟩ := hk.nonempty
      refine ⟨z,hz,?_⟩
      simp [he,ht,early]
    · let z := (p*b)⁻¹ • v
      have hn := (mul_pos h hb.1).ne'
      have hz : B = dilate K z (1-p*b) := by
        have hfun : hom z (1-p*b) = fun x : Plane => (1-p*b) • x + v := by
          funext x
          rw [hom,sub_sub_cancel,show z = (p*b)⁻¹ • v from rfl,smul_smul,
            mul_inv_cancel₀ hn,one_smul]
        rw [dilate,hfun,he]
      exact ⟨z,hk.center_mem (sub_lt_self 1 (mul_pos h hb.1)) (hz ▸ hs),hz⟩
  · rintro ⟨z,hz,rfl⟩
    have hs := early_mono hk hz hp hb.1.le hb.2.le
    rw [show early K z p 0 = K by rw [early,mul_zero,sub_zero,dilate_one]] at hs
    exact ⟨hs,(1-(1-p*b)) • z,rfl⟩

theorem paperLevels_left (hk : Body K) (hz : z ∈ K) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) b) :
    paperLevels K (early K z p b) y b t = early K z p t := by
  rw [paperLevels,if_pos ht.2]
  have ha := div_nonneg ht.1 hb.1.le
  have ha' := sub_nonneg.mpr ((div_le_one hb.1).mpr ht.2)
  have hn := hb.1.ne'
  have h := dilate_mix hk.convex hz zero_le_one (early_scale_pos hp hb.2.le).le
    ha' ha (sub_add_cancel _ _)
  have he : (1-t/b)*1+t/b*(1-p*b) = 1-p*t := by field_simp; ring
  rw [dilate_one,he] at h
  apply Subset.antisymm
  · rintro _ ⟨x,hx,u,hu,rfl⟩
    exact h x hx u hu
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x,hx,hom z (1-p*b) x,mem_image_of_mem _ hx,?_⟩
  ext <;> simp [hom] <;> field_simp <;> ring

theorem paperLevels_joined (hk : Body K) (hz : z ∈ K) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hy : y ∈ early K z p 1) :
    ∀ t ∈ Icc (0:ℝ) 1, paperLevels K (early K z p b) y b t = joined K z y p b t := by
  intro t ht
  rcases le_or_gt t b with h|h
  · rw [joined_left hk hz hp hb hy ⟨ht.1,h⟩,paperLevels_left hk hz hp hb ⟨ht.1,h⟩]
  rw [joined_right hk hz hp hb hy ⟨h.le,ht.2⟩,paperLevels,if_neg (not_le_of_gt h),late]

theorem roof_congr {S T : ℝ → Set Plane} (he : ∀ t ∈ Icc (0:ℝ) 1, S t = T t) :
    roof S = roof T := by
  funext x
  have h : {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ S t} = {t | t ∈ Icc (0:ℝ) 1 ∧ x ∈ T t} := by
    ext t
    exact and_congr_right (fun ht => by rw [he t ht])
  rw [roof,roof,h]

/-- The roof has exactly the prescribed positive levels, up to and including
the peak. The convex-body and inclusion data suffice without any regularity
hypothesis on a proposed family of level sets. -/
theorem paper_roof_spec (hk : Body K) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hs : B ⊆ K)
    (ht : ∃ v : Plane, B = (fun x : Plane => (1-p*b) • x + v) '' K)
    (hy : dilate K y (1-b) ⊆ B) :
    let g := roof (paperLevels K B y b)
    y ∈ B ∧ Shape g ∧ closure (positive g) = K ∧
      (∀ t ∈ Ioc (0:ℝ) 1, level g t = paperLevels K B y b t) ∧
      level g b = B ∧ level g 1 = {y} ∧
      ∀ t ∈ Icc (0:ℝ) 1, radius g t = Dplus p b t := by
  obtain ⟨z,hz,rfl⟩ := (translated_early_iff hk hp hb).mp ⟨hs,ht⟩
  have hy' := (top_mem_iff hk hz hp hb).mpr hy
  have he := paperLevels_joined hk hz hp hb hy'
  have h := joined_tower hk hz hp hb hy'
  dsimp only
  rw [roof_congr he]
  refine ⟨early_mono hk hz hp hb.2.le le_rfl hy',h.shape,
    h.support.trans (joined_zero hk hz hp hb hy'),?_,?_,?_,joined_radius hk hz hp hb hy'⟩
  · intro t h₀
    exact (h.levels h₀).trans (he t ⟨h₀.1.le,h₀.2⟩).symm
  · exact (h.levels ⟨hb.1,hb.2.le⟩).trans
      (joined_left hk hz hp hb hy' (right_mem_Icc.mpr hb.1.le))
  exact (h.levels ⟨zero_lt_one,le_rfl⟩).trans (joined_one hk hz hp hb hy')

theorem paper_family_iff (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    PaperFamily s p b f ↔ TwoCenters s p b f := by
  constructor
  · rintro ⟨K,B,hk,hs,ht,y,hy,hf⟩
    obtain ⟨z,hz,rfl⟩ := (translated_early_iff hk hp hb).mp ⟨hs,ht⟩
    have hy' := (top_mem_iff hk hz hp hb).mpr hy
    rw [roof_congr (paperLevels_joined hk hz hp hb hy')] at hf
    exact ⟨K,hk,z,hz,y,hy',hf⟩
  · rintro ⟨K,hk,z,hz,y,hy,hf⟩
    obtain ⟨hs,ht⟩ := (translated_early_iff hk hp hb (B := early K z p b)).mpr ⟨z,hz,rfl⟩
    refine ⟨K,early K z p b,hk,hs,ht,y,(top_mem_iff hk hz hp hb).mp hy,?_⟩
    rw [roof_congr (paperLevels_joined hk hz hp hb hy)]
    exact hf

theorem paper_family_optimal (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (c : Candidate q r H p b) :
    (Admissible s q r H f ∧ detAt (densityP s f) q = detAt (Delta.shape p b) q ↔
      PaperFamily s p b f) ∧
    (Admissible s q r H f ∧ radiusW (densityRadius s f) q = radiusW (Dplus p b) q ↔
      PaperFamily s p b f) := by
  rw [paper_family_iff c.initial c.knot]
  exact two_centers_optimal hs hq hu c

end Planar.Geometry

