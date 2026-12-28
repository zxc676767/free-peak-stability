import BAQRefined

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ YH ICZ
variable {n : ℕ} {s t c M P Q Z : ℝ}


/-- The normalized all-contact scalar problem. -/
def factorAt (n : ℕ) (s t : ℝ) :=
  IDE.score n s (1-t) 0 t / YJ.score n s (1-t) t

def factor (n : ℕ) (s : ℝ) := sSup (factorAt n s '' Icc (0:ℝ) 1)

theorem score_bound {U V W : ℝ}
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hM : ∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar n s c ≤ M)
    (hp : 0≤P) (hq : 0≤Q) (hz : 0≤Z)
    (hu : 0≤U) (hv : 0≤V) (hw : 0≤W) :
    IDE.score n s P Q Z - IDE.score n s U V W ≤
      |P-U| * M + |Q-V| * M + |Z-W| * M := by
  obtain ⟨d,hd,he⟩ := IDE.balance_exists hn hs hp hq hz
  rw [IDE.score_eq hn hs hp hq hz hd he]
  refine (sub_le_sub_left (IDE.le_score hn hs hu hv hw hd) _).trans ?_
  have ha {r x : ℝ} (hr : 0≤r) (hr' : r≤M) : x*r≤|x| * M :=
    (mul_le_mul_of_nonneg_right (le_abs_self x) hr).trans
      (mul_le_mul_of_nonneg_left hr' (abs_nonneg x))
  have h₀ (c : ℝ) (hc : c∈Ioo (-1:ℝ) 1) (x) : x * price n s c ≤ |x| * M :=
    ha (price_pos (by omega) hs hc).le ((IDE.premium hn hs hc).le.trans (hM _ hc))
  have h₁ : (Z-W)*priceStar n s (-d) ≤ |Z-W| * M :=
    ha ((price_pos (by omega) hs (YJ.flip hd)).trans (IDE.premium hn hs (YJ.flip hd))).le
      (hM _ (YJ.flip hd))
  unfold IDE.payoff
  linarith only [h₀ _ hd (P-U),h₀ _ (YJ.flip hd) (Q-V),h₁]

theorem score_cont (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    {A B C : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (hh : ∀ t∈Icc (0:ℝ) 1, 0≤A t ∧ 0≤B t ∧ 0≤C t) :
    ContinuousOn (fun t => IDE.score n s (A t) (B t) (C t)) (Icc (0:ℝ) 1) := by
  obtain ⟨M,_,hM⟩ := IDE.star_cap hn hs
  intro t ht
  have ht' := hh t ht
  have h₀ : Continuous (fun x => |A x-A t| * M+|B x-B t| * M+|C x-C t| * M) := by fun_prop
  have h₁ := h₀.continuousWithinAt (s:=Icc (0:ℝ) 1) (x:=t) |>.tendsto
  simp only [sub_self,abs_zero,zero_mul,zero_add] at h₁
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₁
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨hu,hv,hw⟩ := hh x hx
  rw [Real.dist_eq,abs_le']
  refine ⟨score_bound hn hs hM hu hv hw ht'.1 ht'.2.1 ht'.2.2,?_⟩
  simpa only [neg_sub,abs_sub_comm (A t),abs_sub_comm (B t),abs_sub_comm (C t)] using
    score_bound hn hs hM ht'.1 ht'.2.1 ht'.2.2 hu hv hw

theorem ordinary_pos (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < YJ.score n s (1-t) t := by
  apply lt_of_lt_of_le _ (YJ.baseline hn hs (sub_nonneg.mpr ht.2) ht.1)
  rw [sub_add_cancel,one_mul]
  exact price_pos hn hs YJ.zero_mem

theorem factor_continuous (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ContinuousOn (factorAt n s) (Icc (0:ℝ) 1) := by
  have ht : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  have hu := score_cont hn hs ht (continuous_const (y:=(0:ℝ))) continuous_id
    (fun t h => ⟨sub_nonneg.mpr h.2,le_rfl,h.1⟩)
  have hv := score_cont hn hs ht continuous_id (continuous_const (y:=(0:ℝ)))
    (fun t h => ⟨sub_nonneg.mpr h.2,h.1,le_rfl⟩)
  simp only [IDE.base] at hv
  exact hu.div hv (fun _ h => (ordinary_pos (by omega) hs h).ne')

theorem attained (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ t∈Icc (0:ℝ) 1, factor n s = factorAt n s t ∧
      ∀ u∈Icc (0:ℝ) 1, factorAt n s u ≤ factor n s := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (factor_continuous hn hs)
  have he : factor n s=factorAt n s t := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hm hu
  exact ⟨t,ht,he,fun u hu => (hm hu).trans_eq he.symm⟩

end Planar.BAQ
