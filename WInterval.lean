import WIntervalPath

/-! At a feasible positive gap and 0 < q ≤ 1, the attainable W set is the
entire closed interval with the sharp endpoints. All values can be realized
on a single prescribed convex body, with a single homothety center.
The final theorem includes zero gap as well. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open WInterval

variable {s q r H a c p b u v : ℝ} {K : Set Plane} {z : Plane}

theorem mixed_attains_on (hs : 0 < s) (hq : 0 < q)
    (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hk : Body K) (hz : z ∈ K) (hu : u ∈ Icc (0:ℝ) 1) :
    let D := blend (bent a c) (Dplus p b) u
    ∃ f, Admissible s q r H f ∧ closure (positive f) = K ∧
      (∀ t ∈ Ioc (0:ℝ) 1, level (toShape s f) t = dilate K z (D t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = D t) ∧
      radiusW (densityRadius s f) q = pathW q a c p b u := by
  let D := blend (bent a c) (Dplus p b) u
  have hd := bent_radius hm.knot hm.slope hm.cap
  have he := Dplus_radius hp.initial hp.knot
  have hr : Radius D := blend_radius hd he hu
  have ha : Antitone (bent a c) := fun _ _ hxy => sub_le_sub_left
    (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy a) le_rfl) hm.slope.le) _
  have hb := plus_antitone hp.initial hp.knot
  have hmon := (blend_antitone ha hb hu).antitoneOn (s:=Icc (0:ℝ) 1)
  have hc : Continuous D := by unfold D blend bent Dplus; fun_prop
  have ht := radial_tower hk hz hr hc hmon
  have hg := ht.shape
  let g := roof (fun t => dilate K z (D t))
  have hspec (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) :
      densityRadius s (fromShape s g) t = D t := by
    rw [densityRadius,hg.to_from hs]
    exact radial_radius hk hz hr hc hmon t ht'
  refine ⟨fromShape s g,⟨hg.fromShape_density hs,
    (blend_prescribed hd he hm.dataPair hp.dataPair hq u).transfer
      (fun t ht' => hspec t ⟨ht'.1.le,ht'.2.le⟩)⟩,?_,?_,hspec,?_⟩
  · rw [hg.fromShape_support hs,ht.support,hr.initial,dilate_one]
  · intro t ht'
    rw [hg.to_from hs]
    exact ht.levels ht'
  · obtain ⟨μ,hμ,_,hD⟩ := hr.law
    have hE (t : ℝ) (ht' : t ∈ Ioo (0:ℝ) 1) :=
      (hspec t ⟨ht'.1.le,ht'.2.le⟩).trans (hD t ht')
    exact (radiusW_eq_auxW q hE).trans (radiusW_eq_auxW q hD).symm

theorem interval_attains_on (hs : 0 < s) (hq : 0 < q)
    (hm : MinCandidate q r H a c) (hp : Candidate q r H p b)
    (hk : Body K) (hz : z ∈ K)
    (hv : v ∈ Icc (radiusW (bent a c) q) (radiusW (Dplus p b) q)) :
    ∃ u ∈ Icc (0:ℝ) 1, ∃ f, Admissible s q r H f ∧ closure (positive f) = K ∧
      (∀ t ∈ Ioc (0:ℝ) 1, level (toShape s f) t =
        dilate K z (blend (bent a c) (Dplus p b) u t)) ∧
      radiusW (densityRadius s f) q = v := by
  rw [← pathW_image hm hp hq] at hv
  obtain ⟨u,hu,hw⟩ := hv
  obtain ⟨f,hf,hsupp,hlev,_,he⟩ := mixed_attains_on hs hq hm hp hk hz hu
  exact ⟨u,hu,f,hf,hsupp,hlev,he.trans hw⟩

theorem attainableW_interval_of_models (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hm : MinCandidate q r H a c) (hp : Candidate q r H p b) :
    attainableW s q r H = Icc (radiusW (bent a c) q) (radiusW (Dplus p b) q) := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨(hm.optimal hq (hf.1.toShape_spec hs).radius_spec hf.2).1,
      (density_optimal hs hq hu hp hf).2.2.1⟩
  · intro hv
    obtain ⟨z,hz⟩ := unit_ball_body.nonempty
    obtain ⟨_,_,f,hf,_,_,he⟩ := interval_attains_on hs hq hm hp unit_ball_body hz hv
    exact ⟨f,hf,he⟩

theorem attainableW_interval (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1) (hh : 0 < H)
    (feasible : ∃ f, Admissible s q r H f) :
    ∃ a c p b, MinCandidate q r H a c ∧ Candidate q r H p b ∧
      radiusW (bent a c) q ≤ radiusW (Dplus p b) q ∧
      attainableW s q r H = Icc (radiusW (bent a c) q) (radiusW (Dplus p b) q) := by
  obtain ⟨f,hf⟩ := feasible
  have hd := (hf.1.toShape_spec hs).radius_spec
  obtain ⟨a,c,hm⟩ := minCandidate_exists_pos hd hf.2 hq hh
  obtain ⟨p,b,hp⟩ := candidate_exists hd hf.2 hq hu hh
  exact ⟨a,c,p,b,hm,hp,(hm.optimal hq (Dplus_radius hp.initial hp.knot) hp.dataPair).1,
    attainableW_interval_of_models hs hq hu hm hp⟩

theorem attainableW_closed_interval (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (feasible : ∃ f, Admissible s q r H f) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ attainableW s q r H = Icc lo hi := by
  obtain ⟨f,hf⟩ := feasible
  obtain ⟨μ,hμ,hm,he⟩ := (hf.1.toShape_spec hs).radius_spec.law
  have hn : 0 ≤ H := (momH_nonneg hm hq).trans_eq
    ((radius_moments hm he hq).1.symm.trans hf.2.2)
  rcases hn.eq_or_lt with hh|hh
  · subst H
    have hr : r ∈ Icc (0:ℝ) 1 := by
      rw [← hf.2.1,densityRadius,mStar_eq hm he hq]
      exact momR_mem hm hq
    exact ⟨0,0,le_rfl,(minus_zero hs hq hr).1.trans (Icc_self (0:ℝ)).symm⟩
  · obtain ⟨_,_,_,_,_,_,hle,hi⟩ := attainableW_interval hs hq hu hh ⟨f,hf⟩
    exact ⟨_,_,hle,hi⟩

end Planar.Geometry
