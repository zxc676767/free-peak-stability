import ThreeSigns
import Improvement

/-! Theorem 8.6. Sharp two-moment optimization over the class of concave
level radii with probability height laws. The parameters are always fixed
in the function being differentiated. -/
noncomputable section
open MeasureTheory Set
namespace Planar
open Delta Compare

def Prescribed (D : ℝ → ℝ) (q r H : ℝ) : Prop := mStar D q = r ∧ radiusH D q = H

structure Candidate (q r H p b : ℝ) : Prop where
  initial : p ∈ Ico (0:ℝ) 1
  knot : b ∈ Ioo (0:ℝ) 1
  dataPair : Prescribed (Dplus p b) q r H

variable {D E : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {q r H p b : ℝ}

theorem mStar_congr (h : ∀ t ∈ J, D t = E t) (v : ℝ) : mStar D v = mStar E v := by
  unfold mStar
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [h t ht]

theorem Prescribed.transfer (h : Prescribed D q r H) (he : ∀ t ∈ J, E t = D t) :
    Prescribed E q r H := by
  unfold Prescribed radiusH
  rw [mStar_congr he q,mStar_congr he (q+1)]
  exact h

theorem Prescribed.matching (h : Prescribed D q r H) (h' : Prescribed E q r H) :
    mStar D q = mStar E q ∧ mStar D (q+1) = mStar E (q+1) := by
  unfold Prescribed radiusH at h h'
  exact ⟨h.1.trans h'.1.symm, by linarith only [h.1,h.2,h'.1,h'.2]⟩

theorem candidate_exists (hd : Radius D) (h : Prescribed D q r H) (hq : 0 < q)
    (hu : q ≤ 1) (hh : 0 < H) : ∃ p b, Candidate q r H p b := by
  obtain ⟨p,b,hp,hb,h0,h1⟩ := hd.match_plus hq hu (h.2.symm ▸ hh)
  refine ⟨p,b,hp,hb,h0.symm.trans h.1,?_⟩
  rw [radiusH,← h0,← h1]
  exact h.2

theorem Candidate.unique (h : Candidate q r H p b) (hq : 0 < q)
    {p' b' : ℝ} (h' : Candidate q r H p' b') : p = p' ∧ b = b' :=
  matching_unique (D := Dplus p b) hq h.initial h.knot rfl rfl h'.initial h'.knot
    (h.dataPair.matching h'.dataPair).1 (h.dataPair.matching h'.dataPair).2

theorem Candidate.formulas (h : Candidate q r H p b) (hq : 0 < q) :
    p = 1-r/pureMoment q b ∧ H/r =
      (∫ t in b..(1:ℝ), (1-t)*t^(q-2))/(∫ t in b..(1:ℝ), t^(q-2)) := by
  obtain ⟨ha,hb⟩ := matching_parameters (D := Dplus p b) hq h.initial h.knot rfl rfl
  have hr := mul_pos (sub_pos.mpr h.initial.2) (pureMoment_pos q h.knot)
  rw [← Dplus_scale p h.knot hq] at hr
  rw [← h.dataPair.1,← h.dataPair.2,tailRatio_complement q h.knot,hb,radiusH,sub_div,div_self hr.ne']
  exact ⟨ha,rfl⟩

theorem Candidate.strict88 (h : Candidate q r H p b) (hq : 0 < q) (hu : q ≤ 1)
    (hh : 0 < H) : sharpR q r + gain q r H < detAt (shape p b) q := by
  obtain ⟨ν,hν,hv⟩ := (Dplus_radius h.initial h.knot).realize
  have eq : detAt (P ν) q = detAt (shape p b) q :=
    detAt_congr hq fun _ hv' => Dplus_P h.initial h.knot hv hv'
  have g := hv.refined hq hu
  rw [← show radiusH (Dplus p b) q = mStar (Dplus p b) q - mStar (Dplus p b) (q+1) from rfl] at g
  rw [eq,h.dataPair.2,h.dataPair.1] at g
  refine lt_of_le_of_ne g.1 fun e => ?_
  have e' := g.2.mp e.symm
  have he := h.dataPair.2
  unfold radiusH at he
  linarith [h.dataPair.1]

/-- Complete comparison, with independent equality tests for Δ and W. -/
theorem Candidate.optimal (h : Candidate q r H p b) (hq : 0 < q) (hu : q ≤ 1)
    (hf : Profile D ν) (hm : Prescribed D q r H) :
    detAt (shape p b) q ≤ detAt (P ν) q ∧
    (detAt (P ν) q = detAt (shape p b) q ↔ ∀ t ∈ J, D t = Dplus p b t) ∧
    radiusW D q ≤ radiusW (Dplus p b) q ∧
    (radiusW D q = radiusW (Dplus p b) q ↔ ∀ t ∈ J, D t = Dplus p b t) := by
  obtain ⟨ν',hν',hf'⟩ := (Dplus_radius h.initial h.knot).realize
  have eq : detAt (P ν') q = detAt (shape p b) q :=
    detAt_congr hq fun _ hv => Dplus_P h.initial h.knot hf' hv
  rw [← eq]
  by_cases he : ∀ t ∈ J, D t = Dplus p b t
  · obtain ⟨e1,e2⟩ := equal_pair hf hf' hq he
    exact ⟨e1.ge,iff_of_true e1 he,e2.le,iff_of_true e2 he⟩
  · obtain ⟨h0,h1⟩ := hm.matching h.dataPair
    obtain ⟨e1,e2⟩ := strict_pair hf hf' h.initial h.knot hq hu h0 h1 he
    exact ⟨e1.le,iff_of_false e1.ne' he,e2.le,iff_of_false e2.ne he⟩

theorem zero_pair (hf : Profile D ν) (hm : Prescribed D q r 0)
    (hq : 0 < q) (hu : q ≤ 1) :
    (∀ t ∈ J, D t = 1-(1-r)*t) ∧ detAt (P ν) q = sharpR q r ∧ radiusW D q = 0 := by
  obtain ⟨μ,hμ,hs,he,hm',hp⟩ := hf.representation
  obtain ⟨eH,eW⟩ := radius_moments hs he hq
  have hend := (momH_eq_zero_iff hs hq).mp (eH.symm.trans hm.2)
  have hdet : detAt (P ν) q = sharpR q r := by
    rw [← hm.1,hm' q hq,detAt_congr hq hp,endpoints_det hs hend hq]
  refine ⟨?_,hdet,eW.trans (endpoints_zero hs hq hend)⟩
  rw [← hm.1] at hdet ⊢
  exact (hf.sharp hq hu).2.mp hdet

/-- The right side of (8.9) is a minimum, and W has a maximum on the
same constraint set. The competitor is constructed in the proof. -/
theorem two_moment_extrema (hq : 0 < q) (hu : q ≤ 1) (hh : 0 < H)
    (hf : ∃ D, Radius D ∧ Prescribed D q r H) :
    ∃ p b, Candidate q r H p b ∧
      IsLeast {d : ℝ | ∃ (D : ℝ → ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧
        Profile D ν ∧ Prescribed D q r H ∧ detAt (P ν) q = d} (detAt (shape p b) q) ∧
      IsGreatest {w : ℝ | ∃ D, Radius D ∧ Prescribed D q r H ∧ radiusW D q = w}
        (radiusW (Dplus p b) q) ∧ sharpR q r + gain q r H < detAt (shape p b) q := by
  obtain ⟨D,hd,hm⟩ := hf
  obtain ⟨p,b,c⟩ := candidate_exists hd hm hq hu hh
  have h := Dplus_radius c.initial c.knot
  obtain ⟨ν,hν,hv⟩ := h.realize
  refine ⟨p,b,c,⟨⟨_,ν,hν,hv,c.dataPair,detAt_congr hq (fun _ hx =>
    Dplus_P c.initial c.knot hv hx)⟩,?_⟩,⟨⟨_,h,c.dataPair,rfl⟩,?_⟩,c.strict88 hq hu hh⟩
  · rintro d ⟨E,ν',hν',he,hm',rfl⟩
    exact (c.optimal hq hu he hm').1
  · rintro w ⟨E,he,hm',rfl⟩
    obtain ⟨ν',hν',he'⟩ := he.realize
    exact (c.optimal hq hu he' hm').2.2.1

end Planar
