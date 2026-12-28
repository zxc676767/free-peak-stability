import BAQFactor

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ YH ICZ
variable {n : ℕ} {s t c M P Q Z : ℝ}


theorem factor_gt_one (hn : 1<n) (hs : 0<1+(n:ℝ)*s) : 1<factor n s := by
  obtain ⟨_,_,_,hb⟩ := attained hn hs
  have ht : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  apply lt_of_lt_of_le _ (hb _ ht)
  rw [factorAt,lt_div_iff₀ (ordinary_pos (by omega) hs ht),one_mul,← IDE.base]
  exact IDE.gap hn hs (sub_nonneg.mpr ht.2) ht.1 le_rfl le_rfl ht.1 (by ring) zero_lt_one

theorem factor_lt (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hM : ∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar n s c ≤ M) :
    factor n s < M / price n s 0 := by
  obtain ⟨t,ht,he,_⟩ := attained hn hs
  have hp := price_pos (by omega) hs YJ.zero_mem
  have hM' := (hp.trans (IDE.premium hn hs YJ.zero_mem)).trans_le (hM _ YJ.zero_mem)
  have hP := sub_nonneg.mpr ht.2
  obtain ⟨d,hd,hb⟩ := IDE.balance_exists hn hs hP (le_refl (0:ℝ)) ht.1
  have hi := (IDE.premium hn hs hd).trans_le (hM d hd)
  have hj := mul_le_mul_of_nonneg_left (hM _ (YJ.flip hd)) ht.1
  rw [he,factorAt,div_lt_div_iff₀ (ordinary_pos (by omega) hs ht) hp,
    IDE.score_eq hn hs hP le_rfl ht.1 hd hb,IDE.payoff,zero_mul,add_zero]
  rcases hP.eq_or_lt with h|h
  · have ht' : t=1 := by linarith only [h]
    have hu := (YJ.score_gap (by omega) hs hP ht.1).mpr (by linarith only [h,ht'])
    rw [sub_add_cancel,one_mul] at hu
    rw [←h,zero_mul,zero_add]
    rw [ht',one_mul]
    rw [←h,ht'] at hu
    exact (mul_le_mul_of_nonneg_right (hM _ (YJ.flip hd)) hp.le).trans_lt
      (mul_lt_mul_of_pos_left hu hM')
  have hl : (1-t)*price n s d+t*priceStar n s (-d)<M := by
    linarith only [mul_lt_mul_of_pos_left hi h,hj]
  have hu := YJ.baseline (by omega) hs hP ht.1
  rw [sub_add_cancel,one_mul] at hu
  exact (mul_lt_mul_of_pos_right hl hp).trans_le (mul_le_mul_of_nonneg_left hu hM'.le)

end Planar.BAQ
