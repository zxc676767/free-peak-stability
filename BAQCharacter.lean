import BAQDual

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ YH ICZ
variable {n : ℕ} {s t c M P Q Z : ℝ}


variable {d z r : ℝ}

theorem factor_zero (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    factorAt n s 0 = 1 := by
  rw [factorAt,IDE.base,div_self (ordinary_pos (by omega) hs
    (left_mem_Icc.mpr zero_le_one)).ne']

/-- At every interior maximizer both coordinates of the dual price
comparison are equalities. At the right endpoint only the second is forced. -/
theorem factor_contact (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (ht : t∈Icc (0:ℝ) 1)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : IDE.Balance n s c (1-t) 0 t)
    (hd : d∈Ioo (-1:ℝ) 1) (ha : YJ.Balance n s d (1-t) t) :
    factorAt n s t = factor n s ↔
      0<t ∧ priceStar n s (-c) = factor n s * price n s (-d) ∧
      price n s c ≤ factor n s * price n s d ∧
      (t<1 → price n s c = factor n s * price n s d) := by
  have hn' : 0<n := by omega
  have hp := sub_nonneg.mpr ht.2
  have hM := zero_lt_one.trans (factor_gt_one hn hs)
  constructor
  · intro he
    have ht' : 0<t := by
      refine ht.1.lt_of_ne ?_
      rintro rfl
      exact (factor_gt_one hn hs).ne ((factor_zero hn hs).symm.trans he)
    obtain ⟨z,hz,hz'⟩ := a_mean hn' hs
    obtain ⟨v,hv,hi,hj⟩ := (factor_dual hn hs hz hz').mp le_rfl c hc
    have hv' : v∈Ioo (-1:ℝ) 1 :=
      ⟨hz.1.trans_le hv.1,hv.2.trans_lt (by linarith only [hz.1])⟩
    rw [factorAt,div_eq_iff (ordinary_pos hn' hs ht).ne',
      IDE.score_eq hn hs hp le_rfl ht.1 hc hb,
      YJ.score_eq hn' hs hp ht.1 hd ha,IDE.payoff,zero_mul,add_zero] at he
    have hvd : v=d := by
      by_contra hne
      have hlt := YJ.gain_lt hn' hs hp ht.1 (by linarith) hd hv' ha (Ne.symm hne)
      unfold YJ.gain at he hlt
      linarith only [he,mul_lt_mul_of_pos_left hlt hM,mul_le_mul_of_nonneg_left hi hp,
        mul_le_mul_of_nonneg_left hj ht.1]
    subst v
    unfold YJ.gain at he
    refine ⟨ht',hj.eq_or_lt.resolve_right ?_,hi,fun ht'' => hi.eq_or_lt.resolve_right ?_⟩
    · intro hlt
      linarith only [he,mul_le_mul_of_nonneg_left hi hp,mul_lt_mul_of_pos_left hlt ht']
    intro hlt
    linarith only [he,mul_lt_mul_of_pos_left hlt (sub_pos.mpr ht''),
      mul_le_mul_of_nonneg_left hj ht.1]
  rintro ⟨_,he,_,hh⟩
  rw [factorAt,div_eq_iff (ordinary_pos hn' hs ht).ne',
    IDE.score_eq hn hs hp le_rfl ht.1 hc hb,YJ.score_eq hn' hs hp ht.1 hd ha,
    IDE.payoff,YJ.gain,he]
  rcases ht.2.eq_or_lt with ht₁|ht₁
  · rw [ht₁];ring
  rw [hh ht₁];ring

theorem maximal_mass (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (ht : t∈Icc (0:ℝ) 1) :
    factorAt n s t = factor n s ↔
      ∃ c∈Ioo (-1:ℝ) 1, ∃ d∈Ioo (-1:ℝ) 1,
        IDE.Balance n s c (1-t) 0 t ∧ YJ.Balance n s d (1-t) t ∧
        0<t ∧ priceStar n s (-c) = factor n s * price n s (-d) ∧
        price n s c ≤ factor n s * price n s d ∧
        (t<1 → price n s c = factor n s * price n s d) := by
  constructor
  · intro h
    obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs (sub_nonneg.mpr ht.2) (le_refl (0:ℝ)) ht.1
    obtain ⟨d,hd,ha⟩ := YJ.balance_exists (by omega) hs (sub_nonneg.mpr ht.2) ht.1
    exact ⟨c,hc,d,hd,hb,ha,(factor_contact hn hs ht hc hb hd ha).mp h⟩
  rintro ⟨c,hc,d,hd,hb,ha,hh⟩
  exact (factor_contact hn hs ht hc hb hd ha).mpr hh

end Planar.BAQ
