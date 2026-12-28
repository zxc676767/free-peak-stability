import WorkedMoments

/-! The opposing optimizers of W at (q,r,H)=(1/2,1/2,1/4), viewed as
actual densities. The endpoint with smaller W has larger determinant. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta Compare
variable {s : ℝ}

theorem worked_extrema (hs : 0 < s) :
    IsLeast (attainableW s (1/2) (1/2) (1/4)) (1/3) ∧
    IsGreatest (attainableW s (1/2) (1/2) (1/4)) (3/8) ∧ (1/3:ℝ) < 3/8 ∧
    IsLeast (attainableDelta s (1/2) (1/2) (1/4)) (detAt (Delta.shape (1/4) (1/4)) (1/2)) ∧
    ∀ f, Admissible s (1/2) (1/2) (1/4) f →
      (radiusW (densityRadius s f) (1/2) = 1/3 ↔
        ∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = bent (1/16) (8/9) t) ∧
      (radiusW (densityRadius s f) (1/2) = 3/8 ↔
        ∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = Dplus (1/4) (1/4) t) ∧
      (detAt (densityP s f) (1/2) = detAt (Delta.shape (1/4) (1/4)) (1/2) ↔
        radiusW (densityRadius s f) (1/2) = 3/8) := by
  have hq : (0:ℝ) < 1/2 := by norm_num
  have hu : (1/2:ℝ) ≤ 1 := by norm_num
  have hh : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨f,hf,_⟩ := density_attains hs worked_plus.1
  have feasible : ∃ g, Admissible s (1/2) (1/2) (1/4) g := ⟨f,hf⟩
  obtain ⟨_,a,c,ha,hc,hcap,_,_,hm,hmin,hme,_⟩ := proposition87 hs hq hh feasible
  have hm' : MinCandidate (1/2) (1/2) (1/4) a c := ⟨ha,hc,hcap,hm⟩
  obtain ⟨rfl,rfl⟩ := worked_minus.1.unique hq hm'
  rw [← worked_minus.1.value hq,worked_minus.2] at hmin hme
  obtain ⟨_,p,b,_,hb,hp,hbe,hdet,hmax,_,he,_⟩ := theorem86 hs hq hu hh feasible
  have e := worked_plus.1.formulas hq
  have eb := (hbe _ worked_plus.1.knot).mp e.2
  subst b
  have ep := hp.trans e.1.symm
  subst ep
  rw [worked_plus.2] at hmax he
  refine ⟨hmin,hmax,by norm_num,hdet,?_⟩
  intro g hg
  obtain ⟨hd,hw⟩ := he g hg
  refine ⟨(hme g hg).1,hw.trans ⟨?_,fun h t ht => h t ⟨ht.1.le,ht.2.le⟩⟩,hd.trans hw.symm⟩
  exact fun h => (hg.1.toShape_spec hs).extend (Dplus_initial _ worked_plus.1.knot)
    (Dplus_continuous _ _).continuousAt h

theorem worked_gap (hs : 0 < s) {f g : Plane → ℝ}
    (hf : Admissible s (1/2) (1/2) (1/4) f) (hwf : radiusW (densityRadius s f) (1/2) = 1/3)
    (hg : Admissible s (1/2) (1/2) (1/4) g) (hwg : radiusW (densityRadius s g) (1/2) = 3/8) :
    detAt (densityP s g) (1/2) < detAt (densityP s f) (1/2) ∧
    detAt (densityP s f) (1/2) - detAt (densityP s g) (1/2) =
      -176465/746496 + (447325/279936)*Real.log 2 + (151759/1679616)*(Real.log 2)^2 := by
  obtain ⟨_,_,_,_,he⟩ := worked_extrema hs
  have hd := (he f hf).1.mp hwf
  have e := (he g hg).2.2.mpr hwg
  have h := hf.1.toShape_spec hs
  letI := h.height_prob
  have hpr : Profile (bent (1/16) (8/9)) (heightLaw (toShape s f)) := by
    refine ⟨bent_radius worked_minus.1.knot worked_minus.1.slope worked_minus.1.cap,
      h.profile.support,fun t ht => ?_⟩
    rw [← hd t ⟨ht.1.le,ht.2.le⟩]
    exact h.profile.tail t ht
  have hp : ∀ v : ℝ, 0 < v → densityP s f v = exampleMinus v :=
    fun _ hv => (bent_profileP hpr worked_minus.1.knot hv).trans (minus_integral hv)
  rw [e,detAt_congr (by norm_num : (0:ℝ) < 1/2) hp]
  exact ⟨example_delta_strict,example_delta_exact⟩

theorem worked_pair (hs : 0 < s) :
    ∃ f g, Admissible s (1/2) (1/2) (1/4) f ∧ Admissible s (1/2) (1/2) (1/4) g ∧
      (∀ t ∈ Icc (0:ℝ) 1, densityRadius s f t = 1-8/9*max (t-1/16) 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, densityRadius s g t = 1-t/4-max (t-1/4) 0) ∧
      radiusW (densityRadius s f) (1/2) = 1/3 ∧ radiusW (densityRadius s g) (1/2) = 3/8 ∧
      detAt (densityP s g) (1/2) < detAt (densityP s f) (1/2) := by
  obtain ⟨hmin,hmax,_,_,he⟩ := worked_extrema hs
  obtain ⟨f,hf,hwf⟩ := hmin.1
  obtain ⟨g,hg,hwg⟩ := hmax.1
  refine ⟨f,g,hf,hg,(he f hf).1.mp hwf,?_,hwf,hwg,(worked_gap hs hf hwf hg hwg).1⟩
  intro t ht
  rw [(he g hg).2.1.mp hwg t ht,Dplus]
  ring

end Planar.Geometry
