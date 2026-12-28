import BAQFactor

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ YH ICZ
variable {n : ℕ} {s t c M P Q Z : ℝ}


theorem score_scale (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : 0≤P) (hq : 0≤Q) (hz : 0≤Z)
    {k : ℝ} (hk : 0≤k) :
    IDE.score n s (k*P) (k*Q) (k*Z) = k*IDE.score n s P Q Z := by
  obtain ⟨d,hd,he⟩ := IDE.balance_exists hn hs hp hq hz
  have he' : IDE.Balance n s d (k*P) (k*Q) (k*Z) := by
    unfold IDE.Balance at *
    rw [mul_assoc,he,mul_add,←mul_assoc,←mul_assoc]
  rw [IDE.score_eq hn hs (mul_nonneg hk hp) (mul_nonneg hk hq) (mul_nonneg hk hz) hd he',
    IDE.score_eq hn hs hp hq hz hd he,IDE.payoff,IDE.payoff]
  ring

theorem ordinary_scale (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : 0≤P) (hq : 0≤Q)
    {k : ℝ} (hk : 0≤k) :
    YJ.score n s (k*P) (k*Q) = k*YJ.score n s P Q := by
  simpa only [mul_zero,IDE.base] using score_scale hn hs hp hq (le_refl (0:ℝ)) hk

theorem scalar_full (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : 0≤P) (hq : 0≤Q)
    (h : 0<P+Q) :
    YJ.score n s P Q > 0 ∧
    IDE.score n s P 0 Q = YJ.score n s P Q * factorAt n s (Q/(P+Q)) := by
  let k := P+Q
  let t := Q/k
  have ht : t∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg hq h.le,(div_le_one h).mpr (le_add_of_nonneg_left hp)⟩
  have hk : k*t=Q := mul_div_cancel₀ _ h.ne'
  have hi : k*(1-t)=P := by rw [mul_sub,hk,mul_one];unfold k;ring
  have hm := score_scale hn hs (sub_nonneg.mpr ht.2) (le_refl (0:ℝ)) ht.1 (show 0≤k from h.le)
  have hv := ordinary_scale hn hs (sub_nonneg.mpr ht.2) ht.1 (show 0≤k from h.le)
  rw [hi,hk,mul_zero] at hm
  rw [hi,hk] at hv
  have ha := ordinary_pos (by omega) hs ht
  refine ⟨(mul_pos h ha).trans_eq hv.symm,?_⟩
  rw [hv,hm,factorAt,mul_assoc]
  exact congrArg (k * ·) (mul_div_cancel₀ _ ha.ne').symm

theorem scalar (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : 0≤P) (hq : 0≤Q) (hz : 0≤Z) :
    IDE.score n s P Q Z ≤ YJ.score n s P (Q+Z) * factor n s ∧
    (IDE.score n s P Q Z = YJ.score n s P (Q+Z) * factor n s ↔
      P+(Q+Z)=0 ∨ Q=0 ∧ factorAt n s ((Q+Z)/(P+(Q+Z)))=factor n s) := by
  rcases (add_nonneg hp (add_nonneg hq hz)).eq_or_lt with he|he
  · have h₁ : P=0 := by linarith
    have h₂ : Q=0 := by linarith
    have h₃ : Z=0 := by linarith
    subst P Q Z
    have ht := score_scale hn hs zero_le_one zero_le_one zero_le_one (le_refl (0:ℝ))
    simp only [zero_mul] at ht
    simp only [zero_add,←IDE.base n s 0 0,ht,zero_mul,le_refl,true_or,and_self]
  obtain ⟨_,_,_,hb⟩ := attained hn hs
  have ht : (Q+Z)/(P+(Q+Z)) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (add_nonneg hq hz) he.le,(div_le_one he).mpr (le_add_of_nonneg_left hp)⟩
  obtain ⟨hpos,hfull⟩ := scalar_full hn hs hp (add_nonneg hq hz) he
  have hle := mul_le_mul_of_nonneg_left (hb _ ht) hpos.le
  rw [←hfull] at hle
  rcases hq.eq_or_lt with h₀|h₀
  · subst Q
    simp only [zero_add] at *
    refine ⟨hle,?_⟩
    rw [hfull,mul_right_inj' hpos.ne']
    simp [he.ne']
  have hlt := IDE.gap hn hs hp hq hz (le_refl (0:ℝ)) (add_nonneg hq hz)
    (by ring) (by linarith only [h₀] : Z<Q+Z)
  have hstrict := hlt.trans_le hle
  exact ⟨hstrict.le,iff_of_false hstrict.ne (by simp [he.ne',h₀.ne'])⟩

/-- Least multiplier valid on all triples of nonnegative scalar masses. -/
theorem least_factor (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    IsLeast {v : ℝ | ∀ P Q Z : ℝ, 0≤P → 0≤Q → 0≤Z →
      IDE.score n s P Q Z ≤ YJ.score n s P (Q+Z) * v} (factor n s) := by
  refine ⟨fun _ _ _ hp hq hz => (scalar hn hs hp hq hz).1,fun v hv => ?_⟩
  obtain ⟨t,ht,he,_⟩ := attained hn hs
  rw [he,factorAt,div_le_iff₀' (ordinary_pos (by omega) hs ht)]
  simpa only [zero_add] using hv _ _ _ (sub_nonneg.mpr ht.2) (le_refl (0:ℝ)) ht.1

end Planar.BAQ
