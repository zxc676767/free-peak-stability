import LeastDimension

/-! The one-dimensional estimate does not require closed input intervals.
This lets us take strict superlevels of volumes of sections. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

variable {A B C : Set ℝ} {a b : ℝ}

theorem line_upper (hn : A.Nonempty) (hl : BddBelow A) (hu : BddAbove A) :
    volume.real A ≤ sSup A - sInf A := by
  have hs : A ⊆ Icc (sInf A) (sSup A) :=
    fun x hx => ⟨csInf_le hl hx,le_csSup hu hx⟩
  obtain ⟨x,hx⟩ := hn
  simpa only [Real.volume_real_Icc_of_le ((hs hx).1.trans (hs hx).2)] using
    measureReal_mono (μ:=volume) hs isCompact_Icc.measure_lt_top.ne

theorem line_lower (hn : C.Nonempty) (hl : BddBelow C) (hu : BddAbove C)
    (hv : Convex ℝ C) : sSup C - sInf C ≤ volume.real C := by
  have hr : C ⊆ Icc (sInf C) (sSup C) :=
    fun x hx => ⟨csInf_le hl hx,le_csSup hu hx⟩
  have hs : Ioo (sInf C) (sSup C) ⊆ C := by
    intro x hx
    obtain ⟨u,hu',hux⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨v,hv',hxv⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hv.ordConnected.out hu' hv' ⟨hux.le,hxv.le⟩
  have h := measureReal_mono (μ:=volume) hs
    ((measure_mono hr).trans_lt isCompact_Icc.measure_lt_top).ne
  rw [Real.volume_real_Ioo] at h
  exact (le_max_left _ _).trans h

theorem line_width (na : A.Nonempty) (nb : B.Nonempty)
    (la : BddBelow A) (ua : BddAbove A) (lb : BddBelow B) (ub : BddAbove B)
    (lc : BddBelow C) (uc : BddAbove C) (vc : Convex ℝ C)
    (ea : 0 ≤ a) (eb : 0 ≤ b)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) :
    a * volume.real A + b * volume.real B ≤ volume.real C := by
  have nc : C.Nonempty := ⟨_,hm _ na.choose_spec _ nb.choose_spec⟩
  let I := Icc (sInf C) (sSup C)
  have he : closure I = I := isClosed_Icc.closure_eq
  have ht (x : ℝ) (hx : x ∈ closure A) (y : ℝ) (hy : y ∈ closure B) :
      a*x+b*y ∈ I := by
    have h1 (u : ℝ) (h : u ∈ A) : MapsTo (fun v => a*u+b*v) B I := by
      intro v hv
      exact ⟨csInf_le lc (hm _ h _ hv),le_csSup uc (hm _ h _ hv)⟩
    have h2 : MapsTo (fun u => a*u+b*y) A I := by
      intro u hu
      have h3 := (h1 _ hu).closure (by fun_prop) hy
      rwa [he] at h3
    have h3 := h2.closure (by fun_prop) hx
    rwa [he] at h3
  have h₁ := (ht _ (csInf_mem_closure na la) _ (csInf_mem_closure nb lb)).1
  have h₂ := (ht _ (csSup_mem_closure na ua) _ (csSup_mem_closure nb ub)).2
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (line_upper na la ua) ea)
    (mul_le_mul_of_nonneg_left (line_upper nb lb ub) eb)) ?_
  exact le_trans (by linarith only [h₁,h₂]) (line_lower nc lc uc vc)

theorem line_bm (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (vc : Convex ℝ C) (pa : 0 < volume.real A) (pb : 0 < volume.real B)
    (ea : 0 ≤ a) (eb : 0 ≤ b) (hm : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) :
    a * volume.real A + b * volume.real B ≤ volume.real C := by
  have na : A.Nonempty := by_contra fun hn => by
    simp [not_nonempty_iff_eq_empty.mp hn] at pa
  have nb : B.Nonempty := by_contra fun hn => by
    simp [not_nonempty_iff_eq_empty.mp hn] at pb
  exact line_width na nb ha.bddBelow ha.bddAbove hb.bddBelow hb.bddAbove
    hc.bddBelow hc.bddAbove vc ea eb hm

end Planar.ND