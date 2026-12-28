import PRUpper

/-! Continuation to the peak, including the case of a degenerate peak
body. Closedness of the projection requires compactness only in the
body coordinate. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND Ref CX BL
variable {n : ℕ} {s c : ℝ} {f u : Space n → ℝ} {F : ℝ → ℝ}
variable {z x : Space n} {H : Set (Space n)}

theorem closed_times (hc : IsCompact H) (hf : Continuous F) (z x : Space n) :
    IsClosed {t | x ∈ (fun y => z + F t • y) '' H} := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc
  let g : ℝ × H → Space n := fun p => z + F p.1 • (p.2 : Space n)
  have hg : Continuous g := continuous_const.add
    ((hf.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  have he : {t | x ∈ (fun y => z + F t • y) '' H} = Prod.fst '' {p | g p = x} := by
    ext t
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨(t,⟨y,hy⟩),he,rfl⟩
    rintro ⟨⟨t,y⟩,hy,rfl⟩
    exact ⟨y,y.property,hy⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hg continuous_const)

theorem mem_zero (hf : Law s f) :
    x ∈ level f 0 ↔ ∀ t > 0, x ∈ level f t := by
  refine ⟨fun hx _ ht => nested hf ht.le hx,fun hx => hf.level_iff.mpr ⟨?_,?_⟩⟩
  · exact (hf.level_iff.mp (hx 1 one_pos)).1
  by_contra! hk
  obtain ⟨t,ht,he⟩ := exists_between hk
  exact not_le.mpr he (hf.level_iff.mp (hx t ht)).2

theorem Model.peak (hf : Law s f) (hF : Continuous F) (hm : Monotone F)
    (hp : 0 ≤ F 0) (h : Model (level f) (Ioi 0) F) :
    Model (level f) (Ici 0) F := by
  obtain ⟨z,H,hH,hz,he⟩ := h
  refine ⟨z,H,hH,hz,?_⟩
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
  · ext x
    rw [mem_zero hf]
    constructor
    · intro hx
      have hs : Ioi (0:ℝ) ⊆ {t | x ∈ (fun y => z + F t • y) '' H} := by
        intro t ht
        rw [mem_setOf_eq,← he t ht]
        exact hx t ht
      have hh := closure_minimal hs (closed_times hH.compact hF z x)
      rw [closure_Ioi] at hh
      exact hh (left_mem_Ici)
    rintro ⟨v,hv,rfl⟩ t ht
    rw [he _ ht]
    have h' := hm ht.le
    rcases (hp.trans h').eq_or_lt with ht'|ht'
    · rw [← ht',show F 0 = 0 from le_antisymm (h'.trans_eq ht'.symm) hp]
      exact mem_image_of_mem _ hv
    refine ⟨_,hH.convex hv hz (div_nonneg hp ht'.le)
      (sub_nonneg.mpr ((div_le_one ht').mpr h')) (by ring),?_⟩
    simp only [smul_zero,add_zero,smul_smul,mul_div_cancel₀ _ ht'.ne']
  exact he t ht

theorem upper_geometric_iff (hf : Law s f) (hn : 0 < n) (hc : 0 ≤ c) :
    ProfileOf f (BP.high s c) ↔ Model (level f) (Ici 0) (BP.high s c) := by
  rw [upper_profile_iff hf hn hc]
  refine ⟨Model.peak hf ((T_continuous s).add continuous_const)
    (fun _ _ h => add_le_add_right ((T_strict s).monotone h) c) ?_,?_⟩
  · simpa only [BP.high,T_zero,zero_add] using hc
  rintro ⟨z,H,hH,hz,he⟩
  exact ⟨z,H,hH,hz,fun t ht => he t (show 0 ≤ t from le_of_lt ht)⟩

theorem upper_geometric_equality (hf : Law s f) (hu : Law s u) (hn : 0 < n)
    (hs : 0 < 1+(n:ℝ)*s) (hc : 0 < c) (hu' : ProfileOf u (BP.high s c))
    (he : mean f = mean u) :
    variance f = variance u ↔ Model (level f) (Ici 0) (BP.high s c) :=
  (BL.upper hf hu hn hs hc hu' he).eq.trans (upper_geometric_iff hf hn hc.le)

end Planar.PR
