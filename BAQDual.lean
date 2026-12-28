import BAQScalar
import BAQStrict

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ YH ICZ
variable {n : ℕ} {s t c M P Q Z : ℝ}


variable {d z r : ℝ}

/-- The marked price pair at c is bounded componentwise by one
rescaled ordinary price pair. -/
def Covers (n : ℕ) (s r c d : ℝ) : Prop :=
  price n s c ≤ r * price n s d ∧
  priceStar n s (-c) ≤ r * price n s (-d)

theorem balance_weight (hs : 0<1+(n:ℝ)*s) (hz : z∈Ioo (-1:ℝ) 0)
    (he : a n s z=q n s) (hd : d∈Icc z (-z)) :
    ∃ t∈Icc (0:ℝ) 1, YJ.Balance n s d (1-t) t := by
  have h₀ : z∈Ioo (-1:ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
  have h₁ : d ∈ Ioo (-1:ℝ) 1 := ⟨hz.1.trans_le hd.1,hd.2.trans_lt (by linarith only [hz.1])⟩
  have ha := (a_strict hs).antitoneOn h₀ h₁ hd.1
  have hb := (a_strict hs).antitoneOn h₀ (YJ.flip h₁) (by linarith only [hd.2] : z≤ -d)
  rw [he] at ha hb
  have hc : Continuous (fun t : ℝ => (1-t)*(a n s d-q n s)-t*(a n s (-d)-q n s)) := by
    fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ)∈_ from ⟨by simp; exact ha,by simp; exact hb⟩)
  exact ⟨t,ht,sub_eq_zero.mp ht'⟩

theorem factor_price (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : factor n s ≤ r) (hc : c ∈ Ioo (-1:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (hd : d∈Ioo (-1:ℝ) 1) (hb : YJ.Balance n s d (1-t) t) :
    (1-t) * (price n s c-r*price n s d) +
      t * (priceStar n s (-c)-r*price n s (-d)) ≤ 0 := by
  have hp := sub_nonneg.mpr ht.2
  have hu := (least_factor hn hs).1 (1-t) 0 t hp le_rfl ht.1
  rw [zero_add] at hu
  have hh := ((IDE.le_score hn hs hp le_rfl ht.1 hc).trans hu).trans
    (mul_le_mul_of_nonneg_left h (ordinary_pos (by omega) hs ht).le)
  rw [IDE.payoff,YJ.score_eq (by omega) hs hp ht.1 hd hb,YJ.gain] at hh
  linarith only [hh]

/-- Dual characterization of the scalar comparison. The witnesses can be
taken on the closed interval between the two ordinary one-sign optima. -/
theorem factor_dual (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hz : z ∈ Ioo (-1:ℝ) 0) (he : a n s z=q n s) :
    factor n s ≤ r ↔
      ∀ c∈Ioo (-1:ℝ) 1, ∃ d∈Icc z (-z), Covers n s r c d := by
  have hz' : z≤-z := by linarith only [hz.2]
  have hI : Icc z (-z) ⊆ Ioo (-1:ℝ) 1 := fun _ hd =>
    ⟨hz.1.trans_le hd.1,hd.2.trans_lt (by linarith only [hz.1])⟩
  have h₁ := left_mem_Icc.mpr hz'
  have h₂ := right_mem_Icc.mpr hz'
  constructor
  · intro hv c hc
    let U := fun d => price n s c - r * price n s d
    let V := fun d => priceStar n s (-c) - r * price n s (-d)
    have hl : U z ≤ 0 := by
      simpa only [U,sub_zero,zero_mul,mul_zero,one_mul,add_zero] using
        factor_price hn hs hv hc (left_mem_Icc.mpr zero_le_one) (hI h₁)
          (by simp [YJ.Balance,he])
    have hr : V (-z) ≤ 0 := by
      simpa only [V,sub_self,zero_mul,zero_add,one_mul] using
        factor_price hn hs hv hc (right_mem_Icc.mpr zero_le_one) (hI h₂)
          (by simp [YJ.Balance,he])
    by_cases h : V z ≤ U z
    · exact ⟨z,h₁,sub_nonpos.mp hl,sub_nonpos.mp (h.trans hl)⟩
    by_cases h' : U (-z) ≤ V (-z)
    · exact ⟨-z,h₂,sub_nonpos.mp (h'.trans hr),sub_nonpos.mp hr⟩
    have hp := price_cont (by omega) hs
    have hu : ContinuousOn U (Icc z (-z)) :=
      continuousOn_const.sub (continuousOn_const.mul (hp.mono hI))
    have hw : ContinuousOn V (Icc z (-z)) :=
      continuousOn_const.sub (continuousOn_const.mul (hp.comp continuous_neg.continuousOn
        (fun _ hd => YJ.flip (hI hd))))
    obtain ⟨d,hd,hD⟩ := intermediate_value_Icc hz' (hu.sub hw)
      (show (0:ℝ) ∈ _ from ⟨sub_nonpos.mpr (lt_of_not_ge h).le,
        sub_nonneg.mpr (lt_of_not_ge h').le⟩)
    have hd' : U d=V d := sub_eq_zero.mp hD
    obtain ⟨t,ht,hb⟩ := balance_weight hs hz he hd
    have hh : (1-t)*U d+t*V d≤0 := factor_price hn hs hv hc ht (hI hd) hb
    rw [hd',←add_mul,sub_add_cancel,one_mul] at hh
    exact ⟨d,hd,sub_nonpos.mp (hd'.trans_le hh),sub_nonpos.mp hh⟩
  intro h
  obtain ⟨t,ht,ht',_⟩ := attained hn hs
  have hP := sub_nonneg.mpr ht.2
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs hP (le_refl (0:ℝ)) ht.1
  obtain ⟨d,hd,hx,hy⟩ := h _ hc
  have hr : 0≤r := by
    by_contra! hu
    exact not_le_of_gt (price_pos (by omega) hs hc)
      (hx.trans (mul_nonpos_of_nonpos_of_nonneg hu.le (price_pos (by omega) hs (hI hd)).le))
  rw [ht',factorAt,div_le_iff₀ (ordinary_pos (by omega) hs ht),
    IDE.score_eq hn hs hP le_rfl ht.1 hc hb,IDE.payoff]
  have hw := mul_le_mul_of_nonneg_left (YJ.le_score (by omega) hs hP ht.1 (hI hd)) hr
  rw [YJ.gain] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hx hP,mul_le_mul_of_nonneg_left hy ht.1]

end Planar.BAQ
