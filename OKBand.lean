import OKPivot
import OBMedian

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {F L : ℝ → ℝ}

def Inside (F L : ℝ → ℝ) (c u : ℝ) := F c ≤ u*F (-c) ∧ u*F c ≤ L (-c)

theorem left (hs : 0<1+2*s) : Left s := ⟨Z_median hs,W_median hs⟩

theorem adapted_prices (hs : 0<1+2*s) (hq : QData s F L) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (hi : Inside F L c u) : Prices s c u (F c/u) := by
  letI := ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have hp := HP.quantile_pos hf hc
  have hp' := HP.quantile_pos hf hc'
  have h₁ : F c/u ≤ F (-c) := (div_le_iff₀ hu).mpr (by rw [mul_comm _ u];exact hi.1)
  have h₂ : u^2*(F c/u) = u*F c := by field_simp;ring
  have h₃ := div_pos hp hu
  exact ⟨ordinary_price hs hf (Ioo_subset_Icc_self hc) (neg_le_neg h₁)
    ((neg_nonpos.mpr h₃.le).trans hp.le),
    ordinary_price hs hf (Ioo_subset_Icc_self hc)
    ((neg_nonpos.mpr hp'.le).trans (mul_pos hu h₃).le) (mul_div_cancel₀ _ hu.ne').le,
    wall_price hs hf hl hc (neg_le_neg (h₂.trans_le hi.2))
      ((neg_nonpos.mpr (mul_pos (sq_pos_of_pos hu) h₃).le).trans hp.le)⟩

theorem range_exact (hs : 0<1+2*s) (hq : QData s F L)
    (hp : LX.Peak F L c) (hu : 0<u) (hi : Inside F L c u) :
    Tendsto (ratio s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have hprices := adapted_prices hs hq hc.1 hu hi
  have he : u*(F c/u) = FG.objective F L c := (mul_div_cancel₀ _ hu.ne').trans hc.2.1.symm
  rcases hi.1.eq_or_lt with he'|h₁
  · have h : aspect F L c=u := by
      rw [aspect,hc.2.1,he',mul_div_cancel_right₀ _ (fit hs hq hc).2.1.ne']
    rw [← h]
    exact calibrated hs hq hc
  have hpos := hp.2.1.trans_eq hc.2.1
  have hg : F c < other F L c := by
    rw [other]
    apply (Real.lt_sqrt hpos.le).mpr
    rw [sq]
    have ht := mul_lt_mul_of_pos_left h₁ hpos
    linarith only [ht,mul_le_mul_of_nonneg_left hi.2 (fit hs hq hc).2.1.le]
  have hm := threshold hs (left hs) hq hp hg
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
  obtain ⟨m,hm',em⟩ := ordinary hs hf hc' hc.2.2.2
  have ep := ordinary_one hs hf hc.1 hm
  obtain ⟨b,d,hb,hbal,heq⟩ := mix_price (u:=u) (a:=0) hs
    (by norm_num) (by ring) (by norm_num) hm' ep em
  rw [← he]
  exact exact_limit hs hu (div_pos hpos hu) hc.1 hprices (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1)
    hb hbal (heq.trans (by rw [he,hc.2.1];ring))

theorem optimal_law (hs : 0<1+2*s)
    (hq : QData s F L) (hp : LX.Peak F L c) :
    let u := aspect F L c
    (∀ᶠ ε in 𝓝[>] (0:ℝ), Law s (lawFn s u (chooseγ s u ε)) ∧
      V.errorV s (lawFn s u (chooseγ s u ε)) = ε) ∧
    Tendsto (ratio s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) :=
  optimal hs (left hs) hq hp

end Planar.OK
