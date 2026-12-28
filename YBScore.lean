import YBOpt

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

variable {u v u' v' N : ℝ}

theorem score_scaled (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0≤u) (hv : 0≤v) (hN : 0≤N) :
    score n s (N*u) (N*v)=N*score n s u v := by
  obtain ⟨d,hd,hb⟩ := balance_exists hn hs hu hv
  have h' : Balance n s d (N*u) (N*v) := by
    unfold Balance
    rw [mul_assoc,mul_assoc N v,hb]
  rw [score_eq hn hs hu hv hd hb,score_eq hn hs (mul_nonneg hN hu) (mul_nonneg hN hv) hd h']
  unfold YJ.gain
  ring

theorem score_compare (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0≤u) (hv : 0≤v)
    (hu' : 0≤u') (hv' : 0≤v') (he : u-v=u'-v') (hl : u+v≤u'+v') :
    score n s u v ≤ score n s u' v' ∧
      (score n s u' v'=score n s u v ↔ u'+v'=u+v) := by
  rcases hl.eq_or_lt with h|h
  · rw [show u'=u by linarith only [he,h],show v'=v by linarith only [he,h]]
    exact ⟨le_rfl,iff_of_true rfl rfl⟩
  obtain ⟨d,hd,hb⟩ := balance_exists hn hs hu hv
  have h₁ := mul_lt_mul_of_pos_right (show u<u' by linarith only [he,h]) (price_pos hn hs hd)
  have h₂ := mul_lt_mul_of_pos_right (show v<v' by linarith only [he,h]) (price_pos hn hs (YJ.flip hd))
  have h₃ : score n s u v < score n s u' v' := by
    rw [score_eq hn hs hu hv hd hb]
    exact (add_lt_add h₁ h₂).trans_le (le_score hn hs hu' hv' hd)
  exact ⟨h₃.le,iff_of_false h₃.ne' h.ne'⟩

theorem score_outside (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0≤u) (hv : 0≤v) (hN : 0<N) (hd : u-v=0-N*β) (hβ : β < -1 ∨ 1 < β) :
    N*price n s c < score n s u v := by
  have hp := price_pos hn hs hc
  have hq := (price_pos hn hs (YJ.flip hc)).le
  rcases hβ with h|h
  · have h₁ : N<u := by linarith only [hd,hv,mul_lt_mul_of_pos_left h hN]
    refine lt_of_lt_of_le ?_ (le_score hn hs hu hv hc)
    exact (mul_lt_mul_of_pos_right h₁ hp).trans_le (le_add_of_nonneg_right (mul_nonneg hv hq))
  have h₂ : N<v := by linarith only [hd,hu,mul_lt_mul_of_pos_left h hN]
  refine lt_of_lt_of_le ?_ (le_score hn hs hu hv (YJ.flip hc))
  rw [YJ.gain,neg_neg]
  exact (mul_lt_mul_of_pos_right h₂ hp).trans_le (le_add_of_nonneg_left (mul_nonneg hu hq))

end Planar.YB
