import OKTrapBest


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {ι : Type*} {l : Filter ι} {U ε : ι → ℝ}

/-- Scores attainable at an oriented aspect, allowing a free location
of the vertex in the half of the trapezoid closest to its first wall. -/
def vertexScores (s u ε : ℝ) :=
  {w : ℝ | ∃ v : E, v 0 ≤ 1/2 ∧ ∃ f, Placed s u (chooseγ s u ε) v f ∧ scoreA s f=w}

def vertexBest (s u ε : ℝ) := sSup (vertexScores s u ε)

theorem member_zero (hs : 0<1+2*s) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ u>0, ratio s u ε∈vertexScores s u ε := by
  filter_upwards [HB.adjust_ready (by decide) (adm hs)] with ε h
  intro u hu
  have hv := vol_pos hu
  have hg : 0≤chooseγ s u ε := (mul_pos hv h.2.1).le
  have he : V.errorV s (lawFn s u (chooseγ s u ε)) = ε := by
    rw [LB.exact_gap hs hu hg,chooseγ,mul_div_cancel_left₀ _ hv.ne']
    simpa using h.2.2.2
  exact ⟨0,by simp,_,anchored hs hu hg,by rw [scoreA,he];rfl⟩

theorem vertex_bounds (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : sharp s F L c < r) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ u>0, ratio s u ε≤vertexBest s u ε ∧ vertexBest s u ε < r := by
  obtain ⟨a,ha,hr'⟩ := exists_between hr
  filter_upwards [member_zero hs,uniform_upperV hs hq hp ha] with ε hz he
  intro u hu
  have hb : a∈upperBounds (vertexScores s u ε) := by
    rintro _ ⟨v,hv,f,hpl,rfl⟩
    exact (he u hu _ _ hpl hv).le
  exact ⟨le_csSup ⟨_,hb⟩ (hz _ hu),(csSup_le ⟨_,hz _ hu⟩ hb).trans_lt hr'⟩

theorem vertex_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : ∀ᶠ i in l, 0<U i) (he : Tendsto ε l (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => vertexBest s (U i) (ε i)) l (𝓝 (sharp s F L c)) ↔
      Tendsto U l (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) := by
  constructor
  · intro ht
    refine (hasBasis_nhdsSet _).tendsto_right_iff.mpr ?_
    rintro K ⟨hk,hi⟩
    obtain ⟨r,hr,hg⟩ := uniform_gapV hs hq hp hk hi
    filter_upwards [he.eventually hg,ht.eventually_const_lt hr,hu,
      he.eventually (member_zero hs)] with i hg hr hu hz
    by_contra hn
    apply (not_le.mpr hr)
    refine csSup_le ⟨_,hz _ hu⟩ ?_
    rintro _ ⟨v,hv,f,hpl,rfl⟩
    exact (hg _ hu hn _ _ hpl hv).le
  intro ht
  have hlo := (moving_iff hs hq hp hu he).mpr ht
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    filter_upwards [hu,hlo.eventually_const_lt hr,
      he.eventually (vertex_bounds hs hq hp (lt_add_one (sharp s F L c)))] with i h₁ h₂ h₃
    exact h₂.trans_le (h₃ _ h₁).1
  intro r hr
  filter_upwards [hu,he.eventually (vertex_bounds hs hq hp hr)] with i h₁ h₂
  exact (h₂ _ h₁).2

theorem realizable_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : ∀ᶠ i in l, 0<U i) (he : Tendsto ε l (𝓝[>] (0:ℝ))) :
    (∃ score : ι → ℝ, (∀ᶠ i in l, score i∈vertexScores s (U i) (ε i)) ∧
      Tendsto score l (𝓝 (sharp s F L c))) ↔
      Tendsto U l (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) := by
  constructor
  · rintro ⟨w,hw,ht⟩
    refine (hasBasis_nhdsSet _).tendsto_right_iff.mpr ?_
    rintro K ⟨hk,hi⟩
    obtain ⟨r,hr,hg⟩ := uniform_gapV hs hq hp hk hi
    filter_upwards [he.eventually hg,ht.eventually_const_lt hr,hu,hw] with i hg hr hu hw
    obtain ⟨v,hv,f,hpl,heq⟩ := hw
    exact Classical.byContradiction fun hn => lt_asymm hr (heq.symm.trans_lt (hg _ hu hn _ _ hpl hv))
  intro ht
  refine ⟨fun i => ratio s (U i) (ε i),?_,(moving_iff hs hq hp hu he).mpr ht⟩
  filter_upwards [he.eventually (member_zero hs),hu] with i h h'
  exact h _ h'


end Planar.OK
