import JSMeanBudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- The positive offset of the flat model with matched mean, extended by zero. -/
def matched (s : ℝ) (f : Space n → ℝ) :=
  if h : ∃ c : ℝ, 0<c ∧ BL.mean f = avg n (BP.high s c) then h.choose else 0

theorem matched_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : 0<c)
    (hm : BL.mean f = avg n (BP.high s c)) : matched s f = c := by
  have h : ∃ c : ℝ, 0<c ∧ BL.mean f = avg n (BP.high s c) := ⟨c,hc,hm⟩
  rw [matched,dif_pos h]
  obtain ⟨hp,he⟩ := h.choose_spec
  rcases lt_trichotomy h.choose c with h'|h'|h'
  · exact ((high_strict hn hs hp.le h').ne (hm.symm.trans he)).elim
  · exact h'
  exact ((high_strict hn hs hc.le h').ne (he.symm.trans hm)).elim

theorem near_matched (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : 0<c) :
    ∀ᶠ f in near n s, matched s f ∈ Ioo 0 c ∧ V.loss n s (matched s f) = TS.deficit n s f ∧
      V.gap n s (matched s f) ≤ V.errorV s f := by
  obtain ⟨δ,hδ,h⟩ := V.local_match hn hs hc
  refine near_iff.mpr ⟨δ,hδ,?_⟩
  intro f hf he
  obtain ⟨a,ha,hm,hg⟩ := h f hf he.1 he.2
  rw [matched_eq hn hs ha.1 hm]
  exact ⟨ha,by rw [V.loss,TS.deficit,hm],hg⟩

theorem matched_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    Tendsto (matched s) (near n s) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [near_matched hn hs hε] with f hf
  rw [Real.dist_eq,sub_zero,abs_of_pos hf.1.1]
  exact hf.1.2

def excess (s : ℝ) (f : Space n → ℝ) := V.errorV s f - V.gap n s (matched s f)

end Planar.JS
