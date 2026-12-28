import YJDual

noncomputable section
open Set
namespace Planar.YO
open YH YJ
variable {n : ℕ} {s c P Q P' Q' : ℝ}

theorem balanced (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q)
    (hc : c∈Ioo (-1:ℝ) 1) (he : YJ.gain n s c P Q=score n s P Q) :
    Balance n s c P Q := by
  by_cases hp : 0<P+Q
  · obtain ⟨d,hd,hb⟩ := balance_exists hn hs hP hQ
    rw [score_eq hn hs hP hQ hd hb] at he
    by_cases h : d=c
    · exact h ▸ hb
    exact ((gain_lt hn hs hP hQ hp hd hc hb h).ne he).elim
  rw [Balance,show P=0 by linarith only [hP,hQ,hp],show Q=0 by linarith only [hP,hQ,hp],
    zero_mul,zero_mul]

/-- The two coefficients of the balance equation cannot vanish
simultaneously, so the two mass vectors lie on the same line. -/
theorem parallel (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (h₁ : Balance n s c P Q) (h₂ : Balance n s c P' Q') : P*Q'=P'*Q := by
  unfold Balance at h₁ h₂
  by_contra he
  have h₀ := sub_ne_zero.mpr he
  have hl : (P*Q'-P'*Q)*(a n s c-q n s)=0 := by
    linarith only [congrArg (fun x => Q'*x) h₁,congrArg (fun x => Q*x) h₂]
  have hr : (P*Q'-P'*Q)*(a n s (-c)-q n s)=0 := by
    linarith only [congrArg (fun x => P'*x) h₁,congrArg (fun x => P*x) h₂]
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left h₀)
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left h₀)
  have h := (a_strict hs).injOn hc (YJ.flip hc) (hu.trans hv.symm)
  rw [show c=0 by linarith only [h]] at hu
  exact (a_zero_lt hn hs).ne hu

private theorem mass_le {p q : ℝ} (hp : 0<p) (hq : 0<q) (hP' : 0≤P') (hQ : 0≤Q)
    (hd : P*Q'=P'*Q) (he : P*p+Q*q=P'*p+Q'*q) : P≤P' := by
  by_contra! h
  have hq' : Q<Q' := (mul_lt_mul_iff_of_pos_right hq).mp
    (by linarith only [he,mul_lt_mul_of_pos_right h hp])
  have hh := (mul_le_mul_of_nonneg_right h.le hQ).trans_lt
    (mul_lt_mul_of_pos_left hq' (hP'.trans_lt h))
  exact hh.ne hd.symm

/-- Even in the one-sided and zero-mass cases, a common optimal sign
bias and a common optimum determine the two signed masses uniquely. -/
theorem equal_masses (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hP : 0≤P) (hQ : 0≤Q) (hP' : 0≤P') (hQ' : 0≤Q')
    (hc : c∈Ioo (-1:ℝ) 1)
    (h₁ : YJ.gain n s c P Q=score n s P Q)
    (h₂ : YJ.gain n s c P' Q'=score n s P' Q')
    (he : score n s P Q=score n s P' Q') : P=P' ∧ Q=Q' := by
  have hd := parallel hn hs hc (balanced hn hs hP hQ hc h₁) (balanced hn hs hP' hQ' hc h₂)
  have hg := h₁.trans (he.trans h₂.symm)
  unfold YJ.gain at hg
  have hp := price_pos hn hs hc
  have hq := price_pos hn hs (YJ.flip hc)
  have hu := le_antisymm (mass_le hp hq hP' hQ hd hg) (mass_le hp hq hP hQ' hd.symm hg.symm)
  rw [hu] at hg
  exact ⟨hu,mul_right_cancel₀ hq.ne' (add_left_cancel hg)⟩

end Planar.YO
